-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RadiativeConductiveFiveLaws.Defs
public import RadiativeConductiveFiveLaws.Proofs.SphereAux
import Mathlib.Tactic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Master Lemma 0: Saddle-Free 3D Coupled Complementary Variational Principles

Formalizes Master Lemma 0 (`lem:master`, Section 2):
1. Primal minimum principle (`master_lemma_primal`, eq. `eq:primal_min`) + uniqueness modulo `N_0`.
2. Dual maximum principle (`master_lemma_dual`, eq. `eq:dual_mult`) + equality at physical dual tuple.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeConductiveFiveLaws

private lemma ml_iadd {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x => f x + g x) μ :=
  hf.add hg

private lemma ml_isub {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x => f x - g x) μ :=
  hf.sub hg

private lemma ml_imul {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (c : ℝ) (hf : Integrable f μ) : Integrable (fun x => c * f x) μ :=
  hf.const_mul c

private lemma ml_integral_quad_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h : α → ℝ} {t : ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ)
    (hnn : ∀ᵐ x ∂μ, 0 ≤ f x - 2 * t * g x + t ^ 2 * h x) :
    0 ≤ (∫ x, f x ∂μ) - 2 * t * (∫ x, g x ∂μ) + t ^ 2 * (∫ x, h x ∂μ) := by
  have h1 : (∫ x, f x ∂μ) - 2 * t * (∫ x, g x ∂μ) + t ^ 2 * (∫ x, h x ∂μ) =
      ∫ x, (f x - 2 * t * g x + t ^ 2 * h x) ∂μ := by
    rw [integral_add (ml_isub hf (ml_imul (2 * t) hg)) (ml_imul (t ^ 2) hh),
      integral_sub hf (ml_imul (2 * t) hg), integral_const_mul, integral_const_mul]
  rw [h1]
  exact integral_nonneg_of_ae hnn

/-! ## Private Sphere, Matrix, and Collision Helpers -/

private lemma ml_unit_norm (n : S2) : ‖(n : E3)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp n.property

private lemma ml_unit_inner (n : S2) : inner ℝ (n : E3) (n : E3) = 1 := by
  rw [real_inner_self_eq_norm_sq, ml_unit_norm, one_pow]

private lemma ml_sphere_finite : IsFiniteMeasure sphereSurf := by
  constructor
  apply lt_top_iff_ne_top.mpr
  intro h
  have h' := sphereSurf_univ
  rw [h, ENNReal.toReal_top] at h'
  nlinarith [Real.pi_pos]

private lemma ml_sphere_compact : CompactSpace S2 :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E3) 1)

private lemma ml_sphere_integrable {f : S2 → ℝ} (hf : Continuous f) :
    Integrable f sphereSurf := by
  haveI : IsFiniteMeasure sphereSurf := ml_sphere_finite
  haveI : CompactSpace S2 := ml_sphere_compact
  simpa only [IntegrableOn, Measure.restrict_univ] using
    hf.continuousOn.integrableOn_compact (μ := sphereSurf)
      (isCompact_univ : IsCompact (Set.univ : Set S2))

private lemma ml_hemi_meas (n : S2) : MeasurableSet (hemiPlus n) := by
  unfold hemiPlus
  exact measurableSet_lt measurable_const
    ((continuous_subtypeVal.inner continuous_const).measurable)

private def ml_sphereAct (U : E3 ≃ₗᵢ[ℝ] E3) (Ω : S2) : S2 :=
  ⟨U (Ω : E3), mem_sphere_zero_iff_norm.mpr
    ((U.norm_map (Ω : E3)).trans (ml_unit_norm Ω))⟩

private lemma ml_sphereAct_meas (U : E3 ≃ₗᵢ[ℝ] E3) : Measurable (ml_sphereAct U) := by
  unfold ml_sphereAct
  exact (U.continuous.comp continuous_subtypeVal).measurable.subtype_mk

private def ml_sphereEquiv (U : E3 ≃ₗᵢ[ℝ] E3) : S2 ≃ᵐ S2 where
  toFun := ml_sphereAct U
  invFun := ml_sphereAct U.symm
  left_inv Ω := Subtype.ext (U.symm_apply_apply (Ω : E3))
  right_inv Ω := Subtype.ext (U.apply_symm_apply (Ω : E3))
  measurable_toFun := ml_sphereAct_meas U
  measurable_invFun := ml_sphereAct_meas U.symm

private def ml_radialCone (s : Set S2) : Set E3 :=
  {x | ∃ Ω : S2, Ω ∈ s ∧ ∃ r : ℝ, r ∈ Ioo (0 : ℝ) 1 ∧ r • (Ω : E3) = x}

private lemma ml_sphere_cone_measure (s : Set S2) (hs : MeasurableSet s) :
    sphereSurf s = 3 * volume (ml_radialCone s) := by
  rw [sphereSurf, Measure.toSphere_apply' (μ := volume) hs, finrank_euclideanSpace_fin]
  norm_num only
  apply congrArg (fun t : Set E3 => (3 : ℝ≥0∞) * volume t)
  ext x
  constructor
  · rintro ⟨r, hr, y, ⟨Ω, hΩ, rfl⟩, rfl⟩
    exact ⟨Ω, hΩ, r, hr, rfl⟩
  · rintro ⟨Ω, hΩ, r, hr, rfl⟩
    exact ⟨r, hr, (Ω : E3), ⟨Ω, hΩ, rfl⟩, rfl⟩

private lemma ml_cone_preimage (U : E3 ≃ₗᵢ[ℝ] E3) (s : Set S2) :
    ml_radialCone (ml_sphereAct U ⁻¹' s) = U ⁻¹' ml_radialCone s := by
  ext x
  constructor
  · rintro ⟨Ω, hΩ, r, hr, rfl⟩
    refine ⟨ml_sphereAct U Ω, hΩ, r, hr, ?_⟩
    change r • U (Ω : E3) = U (r • (Ω : E3))
    rw [map_smul]
  · rintro ⟨Ω, hΩ, r, hr, he⟩
    refine ⟨ml_sphereAct U.symm Ω, ?_, r, hr, ?_⟩
    · change ml_sphereAct U (ml_sphereAct U.symm Ω) ∈ s
      have h : ml_sphereAct U (ml_sphereAct U.symm Ω) = Ω :=
        Subtype.ext (U.apply_symm_apply (Ω : E3))
      rwa [h]
    · change r • U.symm (Ω : E3) = x
      apply U.injective
      rw [map_smul, U.apply_symm_apply]
      exact he

private lemma ml_sphere_map (U : E3 ≃ₗᵢ[ℝ] E3) :
    Measure.map (ml_sphereEquiv U) sphereSurf = sphereSurf := by
  ext s hs
  rw [Measure.map_apply (ml_sphereEquiv U).measurable hs]
  change sphereSurf (ml_sphereAct U ⁻¹' s) = sphereSurf s
  rw [ml_sphere_cone_measure _ ((ml_sphereAct_meas U) hs),
    ml_sphere_cone_measure _ hs, ml_cone_preimage]
  have he : MeasurableEmbedding (⇑U) := U.toHomeomorph.measurableEmbedding
  have hm : Measure.map U volume = volume := U.measurePreserving.map_eq
  have hv : volume (U ⁻¹' ml_radialCone s) = volume (ml_radialCone s) := by
    rw [← he.map_apply, hm]
  rw [hv]

private lemma ml_integral_sphereAct (U : E3 ≃ₗᵢ[ℝ] E3) (f : S2 → ℝ) :
    (∫ Ω : S2, f (ml_sphereAct U Ω) ∂sphereSurf) = ∫ Ω : S2, f Ω ∂sphereSurf := by
  change (∫ Ω : S2, f (ml_sphereEquiv U Ω) ∂sphereSurf) = _
  rw [← integral_map_equiv (ml_sphereEquiv U) f, ml_sphere_map]

private def ml_antipodalIso : E3 ≃ₗᵢ[ℝ] E3 where
  toFun x := -x
  invFun x := -x
  left_inv := neg_neg
  right_inv := neg_neg
  map_add' x y := by simp [add_comm]
  map_smul' c x := by change -(c • x) = c • (-x); rw [smul_neg]
  norm_map' := norm_neg

private def ml_mirror (v x : E3) : E3 :=
  x - (2 * inner ℝ x v / inner ℝ v v) • v

private lemma ml_mirror_dot (v x : E3) : inner ℝ (ml_mirror v x) v = -inner ℝ x v := by
  by_cases hv : v = 0
  · simp [hv]
  have hv' : inner ℝ v v ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    positivity
  rw [ml_mirror, inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ hv']
  ring

private lemma ml_mirror_involutive (v : E3) : Function.Involutive (ml_mirror v) := by
  intro x
  change ml_mirror v x - (2 * inner ℝ (ml_mirror v x) v / inner ℝ v v) • v = x
  rw [ml_mirror_dot, ml_mirror]
  rw [show 2 * -inner ℝ x v / inner ℝ v v = -(2 * inner ℝ x v / inner ℝ v v) by ring, neg_smul]
  abel

private lemma ml_mirror_inner (v x y : E3) :
    inner ℝ (ml_mirror v x) (ml_mirror v y) = inner ℝ x y := by
  change inner ℝ (ml_mirror v x) (y - (2 * inner ℝ y v / inner ℝ v v) • v) = _
  rw [inner_sub_right, inner_smul_right, ml_mirror_dot, ml_mirror,
    inner_sub_left, real_inner_smul_left, real_inner_comm v y]
  ring

private def ml_mirrorIso (v : E3) : E3 ≃ₗᵢ[ℝ] E3 where
  toFun := ml_mirror v
  invFun := ml_mirror v
  left_inv := ml_mirror_involutive v
  right_inv := ml_mirror_involutive v
  map_add' x y := by
    simp only [ml_mirror, inner_add_left, mul_add, add_div, add_smul]
    abel
  map_smul' c x := by
    change ml_mirror v (c • x) = c • ml_mirror v x
    simp only [ml_mirror, real_inner_smul_left, smul_sub, smul_smul]
    rw [show 2 * (c * inner ℝ x v) / inner ℝ v v = c * (2 * inner ℝ x v / inner ℝ v v) by ring]
  norm_map' x := by
    have h := ml_mirror_inner v x x
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

private lemma ml_integral_sphere_specular_zero (n : S2) (refl : S2 → S2)
    (hrefl : ∀ Ω, (refl Ω : E3) = reflectVec n Ω)
    {f g : S2 → ℝ} (hf : ∀ Ω, f (refl Ω) = f Ω) (hg : ∀ Ω, g (refl Ω) = g Ω) :
    ∫ Ω : S2, inner ℝ (Ω : E3) (n : E3) * f Ω * g Ω ∂sphereSurf = 0 := by
  have he (Ω : S2) : ml_sphereAct (ml_mirrorIso (n : E3)) Ω = refl Ω := by
    apply Subtype.ext
    change ml_mirror (n : E3) (Ω : E3) = (refl Ω : E3)
    rw [hrefl, reflectVec, ml_mirror, ml_unit_inner, div_one]
  have h := ml_integral_sphereAct (ml_mirrorIso (n : E3))
    (fun Ω : S2 => inner ℝ (Ω : E3) (n : E3) * f Ω * g Ω)
  have hodd : (fun Ω : S2 =>
      inner ℝ (ml_sphereAct (ml_mirrorIso (n : E3)) Ω : E3) (n : E3) *
        f (ml_sphereAct (ml_mirrorIso (n : E3)) Ω) *
        g (ml_sphereAct (ml_mirrorIso (n : E3)) Ω)) =
      fun Ω : S2 => -(inner ℝ (Ω : E3) (n : E3) * f Ω * g Ω) := by
    funext Ω
    have hdot : inner ℝ (ml_sphereAct (ml_mirrorIso (n : E3)) Ω : E3) (n : E3) =
        -inner ℝ (Ω : E3) (n : E3) := ml_mirror_dot (n : E3) (Ω : E3)
    rw [hdot, he, hf, hg]
    ring
  rw [hodd, integral_neg] at h
  linarith

private lemma ml_integrable_hemi_prod (n : S2) {f g : S2 → ℝ}
    (hf1 : Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (n : E3) * f Ω)
      (sphereSurf.restrict (hemiPlus n)))
    (hf2 : Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (n : E3) * (lambertFluct n f Ω) ^ 2)
      (sphereSurf.restrict (hemiPlus n)))
    (hg1 : Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (n : E3) * g Ω)
      (sphereSurf.restrict (hemiPlus n)))
    (hg2 : Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (n : E3) * (lambertFluct n g Ω) ^ 2)
      (sphereSurf.restrict (hemiPlus n))) :
    Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (n : E3) * f Ω * g Ω)
      (sphereSurf.restrict (hemiPlus n)) ∧
    Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (n : E3) *
      lambertFluct n f Ω * lambertFluct n g Ω)
      (sphereSurf.restrict (hemiPlus n)) := by
  let μ := sphereSurf.restrict (hemiPlus n)
  let w : S2 → ℝ := fun Ω : S2 => inner ℝ (Ω : E3) (n : E3)
  have hw_cont : Continuous w := continuous_subtypeVal.inner continuous_const
  have hw_int : Integrable w μ := (ml_sphere_integrable hw_cont).restrict
  have hf_meas : AEStronglyMeasurable f μ := by
    have hdiv : AEStronglyMeasurable (fun Ω : S2 => (w Ω * f Ω) * (w Ω)⁻¹) μ :=
      hf1.aestronglyMeasurable.mul hw_cont.measurable.inv.aestronglyMeasurable
    refine hdiv.congr ?_
    filter_upwards [ae_restrict_mem (ml_hemi_meas n)] with Ω hΩ
    have hwpos : w Ω ≠ 0 := ne_of_gt hΩ
    rw [mul_comm (w Ω) (f Ω), mul_assoc, mul_inv_cancel₀ hwpos, mul_one]
  have hg_meas : AEStronglyMeasurable g μ := by
    have hdiv : AEStronglyMeasurable (fun Ω : S2 => (w Ω * g Ω) * (w Ω)⁻¹) μ :=
      hg1.aestronglyMeasurable.mul hw_cont.measurable.inv.aestronglyMeasurable
    refine hdiv.congr ?_
    filter_upwards [ae_restrict_mem (ml_hemi_meas n)] with Ω hΩ
    have hwpos : w Ω ≠ 0 := ne_of_gt hΩ
    rw [mul_comm (w Ω) (g Ω), mul_assoc, mul_inv_cancel₀ hwpos, mul_one]
  have hfsq : Integrable (fun Ω : S2 => w Ω * (f Ω) ^ 2) μ := by
    have heq : (fun Ω : S2 => w Ω * (f Ω) ^ 2) = fun Ω : S2 =>
        w Ω * (lambertFluct n f Ω) ^ 2 + (2 * lambertAvg n f) * (w Ω * f Ω) -
          (lambertAvg n f) ^ 2 * w Ω := by
      funext Ω; unfold lambertFluct; ring
    rw [heq]
    exact (hf2.add (hf1.const_mul _)).sub (hw_int.const_mul _)
  have hgsq : Integrable (fun Ω : S2 => w Ω * (g Ω) ^ 2) μ := by
    have heq : (fun Ω : S2 => w Ω * (g Ω) ^ 2) = fun Ω : S2 =>
        w Ω * (lambertFluct n g Ω) ^ 2 + (2 * lambertAvg n g) * (w Ω * g Ω) -
          (lambertAvg n g) ^ 2 * w Ω := by
      funext Ω; unfold lambertFluct; ring
    rw [heq]
    exact (hg2.add (hg1.const_mul _)).sub (hw_int.const_mul _)
  have hfg : Integrable (fun Ω : S2 => w Ω * f Ω * g Ω) μ := by
    refine Integrable.mono' (ml_imul (1 / 2 : ℝ) (ml_iadd hfsq hgsq))
      (hf1.aestronglyMeasurable.mul hg_meas) ?_
    filter_upwards [ae_restrict_mem (ml_hemi_meas n)] with Ω hΩ
    have hwpos : 0 ≤ w Ω := le_of_lt hΩ
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hwpos]
    nlinarith [sq_nonneg (|f Ω| - |g Ω|), sq_abs (f Ω), sq_abs (g Ω)]
  refine ⟨hfg, ?_⟩
  have heq : (fun Ω : S2 => w Ω * lambertFluct n f Ω * lambertFluct n g Ω) = fun Ω : S2 =>
      w Ω * f Ω * g Ω - lambertAvg n g * (w Ω * f Ω) - lambertAvg n f * (w Ω * g Ω) +
        (lambertAvg n f * lambertAvg n g) * w Ω := by
    funext Ω; unfold lambertFluct; ring
  rw [heq]
  exact ((hfg.sub (hf1.const_mul _)).sub (hg1.const_mul _)).add (hw_int.const_mul _)

private lemma ml_integrable_sphere_even_odd (n : S2) {f g : S2 → ℝ}
    (hf : ∀ Ω, f (negS2 Ω) = f Ω) (hg : ∀ Ω, g (negS2 Ω) = -g Ω)
    (hhemi : Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (n : E3) * f Ω * g Ω)
      (sphereSurf.restrict (hemiPlus n))) :
    Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (n : E3) * f Ω * g Ω) sphereSurf := by
  let F : S2 → ℝ := fun Ω : S2 => inner ℝ (Ω : E3) (n : E3) * f Ω * g Ω
  have hpar (Ω : S2) : F (negS2 Ω) = F Ω := by
    dsimp only [F]
    rw [hf, hg]
    change inner ℝ (-(Ω : E3)) (n : E3) * f Ω * -g Ω = _
    rw [inner_neg_left]
    ring
  have hneg (Ω : S2) : negS2 Ω ∈ hemiPlus n ↔ inner ℝ (Ω : E3) (n : E3) < 0 := by
    change 0 < inner ℝ (-(Ω : E3)) (n : E3) ↔ _
    rw [inner_neg_left, neg_pos]
  have h1 : Integrable ((hemiPlus n).indicator F) sphereSurf :=
    (integrable_indicator_iff (ml_hemi_meas n)).mpr hhemi
  have hcomp : (hemiPlus n)ᶜ.indicator F =
      fun Ω : S2 => (hemiPlus n).indicator F (ml_sphereEquiv ml_antipodalIso Ω) := by
    funext Ω
    change (hemiPlus n)ᶜ.indicator F Ω = (hemiPlus n).indicator F (negS2 Ω)
    rcases lt_trichotomy (inner ℝ (Ω : E3) (n : E3)) 0 with h | h | h
    · have hm : Ω ∈ (hemiPlus n)ᶜ := not_lt_of_ge h.le
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem ((hneg Ω).mpr h), hpar]
    · have hm : Ω ∈ (hemiPlus n)ᶜ := not_lt_of_ge h.le
      have hn : negS2 Ω ∉ hemiPlus n := by rw [hneg, h]; exact lt_irrefl _
      rw [Set.indicator_of_mem hm, Set.indicator_of_notMem hn]
      simp [F, h]
    · have hm : Ω ∉ (hemiPlus n)ᶜ := fun hc => hc h
      have hn : negS2 Ω ∉ hemiPlus n := fun hh => (not_lt_of_ge h.le) ((hneg Ω).mp hh)
      rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hn]
  have h2 : Integrable ((hemiPlus n)ᶜ.indicator F) sphereSurf := by
    rw [hcomp]
    have hmp : MeasurePreserving (ml_sphereEquiv ml_antipodalIso) sphereSurf sphereSurf :=
      ⟨(ml_sphereEquiv ml_antipodalIso).measurable, ml_sphere_map ml_antipodalIso⟩
    exact (hmp.integrable_comp_emb (ml_sphereEquiv ml_antipodalIso).measurableEmbedding).mpr h1
  have hsum : F = fun Ω : S2 => (hemiPlus n).indicator F Ω + (hemiPlus n)ᶜ.indicator F Ω := by
    funext Ω
    by_cases h : Ω ∈ hemiPlus n
    · rw [Set.indicator_of_mem h, Set.indicator_of_notMem (by simpa using h), add_zero]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_mem h, zero_add]
  change Integrable F sphereSurf
  rw [hsum]
  exact h1.add h2

private lemma ml_lambertAvg_sub_const (n : S2) {f : S2 → ℝ} (c : ℝ)
    (hf : Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (n : E3) * f Ω)
      (sphereSurf.restrict (hemiPlus n))) :
    lambertAvg n (fun Ω : S2 => f Ω - c) = lambertAvg n f - c := by
  have hw : Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (n : E3))
      (sphereSurf.restrict (hemiPlus n)) :=
    (ml_sphere_integrable (continuous_subtypeVal.inner continuous_const)).restrict
  unfold lambertAvg
  have heq : (fun Ω : S2 => inner ℝ (Ω : E3) (n : E3) * (f Ω - c)) =
      fun Ω : S2 => inner ℝ (Ω : E3) (n : E3) * f Ω - c * inner ℝ (Ω : E3) (n : E3) := by
    funext Ω; ring
  rw [heq, integral_sub hf (hw.const_mul c), integral_const_mul, integral_hemiPlus_inner]
  field_simp [Real.pi_ne_zero]

private lemma ml_lambertFluct_sub_const (n : S2) {f : S2 → ℝ} (c : ℝ)
    (hf : Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (n : E3) * f Ω)
      (sphereSurf.restrict (hemiPlus n))) (Ω : S2) :
    lambertFluct n (fun ω => f ω - c) Ω = lambertFluct n f Ω := by
  unfold lambertFluct
  rw [ml_lambertAvg_sub_const n c hf]
  ring

private lemma ml_lambertAvg_sub (n : S2) {f g : S2 → ℝ}
    (hf : Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (n : E3) * f Ω)
      (sphereSurf.restrict (hemiPlus n)))
    (hg : Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (n : E3) * g Ω)
      (sphereSurf.restrict (hemiPlus n))) :
    lambertAvg n (fun Ω : S2 => f Ω - g Ω) = lambertAvg n f - lambertAvg n g := by
  unfold lambertAvg
  have heq : (fun Ω : S2 => inner ℝ (Ω : E3) (n : E3) * (f Ω - g Ω)) =
      fun Ω : S2 => inner ℝ (Ω : E3) (n : E3) * f Ω - inner ℝ (Ω : E3) (n : E3) * g Ω := by
    funext Ω; ring
  rw [heq, integral_sub hf hg]
  ring

private lemma ml_lambertFluct_sub (n : S2) {f g : S2 → ℝ}
    (hf : Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (n : E3) * f Ω)
      (sphereSurf.restrict (hemiPlus n)))
    (hg : Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (n : E3) * g Ω)
      (sphereSurf.restrict (hemiPlus n))) (Ω : S2) :
    lambertFluct n (fun ω => f ω - g ω) Ω = lambertFluct n f Ω - lambertFluct n g Ω := by
  unfold lambertFluct
  rw [ml_lambertAvg_sub n hf hg]
  ring

private lemma ml_matBilin_symm (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsSymm) (u v : E3) :
    matBilin A u v = matBilin A v u := by
  have hij : ∀ i j, A i j = A j i := fun i j => by
    have := congrFun (congrFun hA j) i
    simpa [Matrix.transpose_apply] using this
  unfold matBilin
  simp only [Fin.sum_univ_three, hij 0 1, hij 0 2, hij 1 2]
  ring

private lemma ml_matQuad_sub (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsSymm) (u v : E3) :
    matQuad A (u - v) = matQuad A u - 2 * matBilin A u v + matQuad A v := by
  have hij : ∀ i j, A i j = A j i := fun i j => by
    have := congrFun (congrFun hA j) i
    simpa [Matrix.transpose_apply] using this
  unfold matQuad matBilin
  simp only [Fin.sum_univ_three, PiLp.sub_apply, hij 0 1, hij 0 2, hij 1 2]
  ring

private lemma ml_matQuad_sub_smul (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsSymm) (t : ℝ) (u v : E3) :
    matQuad A (u - t • v) = matQuad A u - 2 * t * matBilin A u v + t ^ 2 * matQuad A v := by
  have hij : ∀ i j, A i j = A j i := fun i j => by
    have := congrFun (congrFun hA j) i
    simpa [Matrix.transpose_apply] using this
  unfold matQuad matBilin
  simp only [Fin.sum_univ_three, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    hij 0 1, hij 0 2, hij 1 2]
  ring

private lemma ml_inner_matApply (A : Matrix (Fin 3) (Fin 3) ℝ) (u v : E3) :
    inner ℝ u (matApply A v) = matBilin A u v := by
  rw [PiLp.inner_apply]
  unfold matApply matBilin
  simp only [Fin.sum_univ_three, Real.inner_apply, WithLp.ofLp_toLp]
  ring

private lemma ml_matApply_mul (A B : Matrix (Fin 3) (Fin 3) ℝ) (v : E3) :
    matApply (A * B) v = matApply A (matApply B v) := by
  ext i
  unfold matApply
  simp only [WithLp.ofLp_toLp, Matrix.mul_apply, Fin.sum_univ_three]
  ring

private lemma ml_matApply_one (v : E3) : matApply (1 : Matrix (Fin 3) (Fin 3) ℝ) v = v := by
  ext i
  unfold matApply
  fin_cases i <;> simp [Fin.sum_univ_three, Matrix.one_apply]

private lemma ml_matApply_neg (A : Matrix (Fin 3) (Fin 3) ℝ) (v : E3) :
    matApply A (-v) = -matApply A v := by
  ext i
  unfold matApply
  simp only [WithLp.ofLp_toLp, PiLp.neg_apply, Fin.sum_univ_three]
  ring

private lemma ml_matBilin_kcInv_qcSol {Freq Bdry : Type*} [MeasurableSpace Freq] [MeasurableSpace Bdry]
    (S : CoupledLinearSystem Freq Bdry) (x : E3) (w g : E3) :
    matBilin (S.kcInv x) w (-matApply (S.kc x) g) = -inner ℝ g w := by
  rw [← ml_inner_matApply, ml_matApply_neg, ← ml_matApply_mul, S.kcInv_mul x, ml_matApply_one,
    inner_neg_right, real_inner_comm]

private lemma ml_matQuad_kcInv_nonneg {Freq Bdry : Type*} [MeasurableSpace Freq] [MeasurableSpace Bdry]
    (S : CoupledLinearSystem Freq Bdry) (x : E3) (w : E3) :
    0 ≤ matQuad (S.kcInv x) w := by
  let v := matApply (S.kcInv x) w
  have hv : matApply (S.kc x) v = w := by
    dsimp only [v]
    rw [← ml_matApply_mul, S.kc_mul_inv x, ml_matApply_one]
  have heq : matQuad (S.kc x) v = matQuad (S.kcInv x) w := by
    unfold matQuad
    rw [← ml_inner_matApply, hv, real_inner_comm, ml_inner_matApply]
  rw [← heq]
  have hk := (S.kc_elliptic x v).1
  nlinarith [S.kmin_pos, sq_nonneg ‖v‖]

private lemma ml_integrable_Phi {Freq Bdry : Type*} [MeasurableSpace Freq] [MeasurableSpace Bdry]
    (S : CoupledLinearSystem Freq Bdry) (ν : Freq) (x : E3) (Ω : S2) :
    Integrable (fun Ω' : S2 => S.Φ ν x (inner ℝ (Ω : E3) (Ω' : E3))) sphereSurf := by
  have hc := S.Pscat_const ν x 1 Ω
  simp only [mul_one] at hc
  by_contra hnot
  rw [integral_undef hnot, mul_zero] at hc
  norm_num at hc

private lemma ml_Pscat_sub_const {Freq Bdry : Type*} [MeasurableSpace Freq] [MeasurableSpace Bdry]
    (S : CoupledLinearSystem Freq Bdry) (ν : Freq) (x : E3) (f : S2 → ℝ) (c : ℝ) (Ω : S2)
    (hf : Integrable (fun Ω' : S2 => S.Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * f Ω') sphereSurf) :
    S.Pscat ν x (fun ω => f ω - c) Ω = S.Pscat ν x f Ω - c := by
  unfold CoupledLinearSystem.Pscat
  have hphi := (ml_integrable_Phi S ν x Ω).mul_const c
  have heq : (fun Ω' : S2 => S.Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * (f Ω' - c)) =
      fun Ω' : S2 => S.Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * f Ω' -
        S.Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * c := by
    funext Ω'; ring
  rw [heq, integral_sub hf hphi, mul_sub, S.Pscat_const ν x c Ω]

private lemma ml_Pscat_sub {Freq Bdry : Type*} [MeasurableSpace Freq] [MeasurableSpace Bdry]
    (S : CoupledLinearSystem Freq Bdry) (ν : Freq) (x : E3) (f g : S2 → ℝ) (Ω : S2)
    (hf : Integrable (fun Ω' : S2 => S.Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * f Ω') sphereSurf)
    (hg : Integrable (fun Ω' : S2 => S.Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * g Ω') sphereSurf) :
    S.Pscat ν x (fun ω => f ω - g ω) Ω = S.Pscat ν x f Ω - S.Pscat ν x g Ω := by
  unfold CoupledLinearSystem.Pscat
  have heq : (fun Ω' : S2 => S.Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * (f Ω' - g Ω')) =
      fun Ω' : S2 => S.Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * f Ω' -
        S.Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * g Ω' := by
    funext Ω'; ring
  rw [heq, integral_sub hf hg, mul_sub]

private lemma ml_integral_sub_Pscat_zero {Freq Bdry : Type*} [MeasurableSpace Freq] [MeasurableSpace Bdry]
    (S : CoupledLinearSystem Freq Bdry) (ν : Freq) (x : E3) (f : S2 → ℝ)
    (hfL2 : IsL2S2 f)
    (hf : Integrable f sphereSurf) (hPf : Integrable (S.Pscat ν x f) sphereSurf) :
    ∫ Ω : S2, (f Ω - S.Pscat ν x f Ω) ∂sphereSurf = 0 := by
  rw [integral_sub hf hPf]
  have hsym := S.Pscat_symm ν x (fun _ => (1 : ℝ)) f (isL2S2_const 1) hfL2
  simp only [one_mul, S.Pscat_const ν x 1] at hsym
  change (∫ Ω : S2, f Ω ∂sphereSurf) - ∫ Ω : S2, S.Pscat ν x f Ω ∂sphereSurf = 0
  unfold CoupledLinearSystem.Pscat
  linarith

private lemma ml_sol_even_stream {Freq Bdry : Type*} [MeasurableSpace Freq] [MeasurableSpace Bdry]
    (S : CoupledLinearSystem Freq Bdry) {θ : H1Field Bdry} {u : Freq → WField Bdry}
    (hsol : S.WeakSolution θ u) (ν : Freq) {x : E3} (hx : x ∈ S.Ω) (Ω : S2) :
    (u ν).evenPart.stream x Ω = -S.Ccoll ν x ((u ν).oddPart.val x) Ω := by
  have hs := hsol.primal_adm.hsqrt ν x hx Ω
  have h1 : (fun ω => -S.CsqrtM ν x ((u ν).oddPart.val x) ω) =
      fun ω => (-1 : ℝ) * S.CsqrtM ν x ((u ν).oddPart.val x) ω := by
    funext ω; ring
  have hL2 := hsol.dual_adm.hL2_u ν x
  rw [← hs, h1, S.CsqrtM_smul ν x (-1) _ (S.CsqrtM_L2 ν x _ hL2),
    S.CsqrtM_sq_apply ν x ((u ν).oddPart.val x) hL2 (hsol.dual_adm.hodd ν x) Ω]
  unfold CoupledLinearSystem.Ccoll CoupledLinearSystem.Pscat
  ring

private lemma ml_sol_odd_stream {Freq Bdry : Type*} [MeasurableSpace Freq] [MeasurableSpace Bdry]
    (S : CoupledLinearSystem Freq Bdry) {θ : H1Field Bdry} {u : Freq → WField Bdry}
    (hsol : S.WeakSolution θ u) (ν : Freq) {x : E3} (hx : x ∈ S.Ω) (Ω : S2) :
    (u ν).oddPart.stream x Ω = -S.Ccoll ν x (fun ω => (u ν).evenPart.val x ω - θ.val x) Ω := by
  have hs := hsol.dual_adm.hsqrt ν x hx Ω
  have hev : ∀ ω, (u ν).evenPart.val x (negS2 ω) - θ.val x = (u ν).evenPart.val x ω - θ.val x := by
    intro ω; rw [hsol.primal_adm.heven ν x ω]
  have hL2 : IsL2S2 (fun ω => (u ν).evenPart.val x ω - θ.val x) :=
    isL2S2_sub (hsol.primal_adm.hL2_u ν x) (isL2S2_const (θ.val x))
  rw [S.CsqrtP_sq_apply ν x _ hL2 hev Ω] at hs
  unfold CoupledLinearSystem.Ccoll CoupledLinearSystem.Pscat
  linarith

private lemma ml_sol_diffuse_parity {Freq Bdry : Type*} [MeasurableSpace Freq] [MeasurableSpace Bdry]
    (S : CoupledLinearSystem Freq Bdry) {θ : H1Field Bdry} {u : Freq → WField Bdry}
    (hsol : S.WeakSolution θ u) (ν : Freq) {b : Bdry} (hb : b ∈ S.ΓD ∪ S.Γ0diff) :
    (2 - S.εw ν b) * lambertAvg (S.normal b) ((u ν).oddPart.tr b) =
      S.εw ν b * (lambertAvg (S.normal b) ((u ν).evenPart.tr b) - S.θw b) ∧
    (∀ Ω ∈ hemiPlus (S.normal b),
      lambertFluct (S.normal b) ((u ν).oddPart.tr b) Ω =
        lambertFluct (S.normal b) ((u ν).evenPart.tr b) Ω) := by
  have he_int := (hsol.primal_adm.hint_hemi ν b hb).1
  have ho_int := (hsol.dual_adm.hint_hemi ν b hb).1
  have hu_int : Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (S.normal b : E3) * (u ν).tr b Ω)
      (sphereSurf.restrict (hemiPlus (S.normal b))) := by
    have heq : (fun Ω : S2 => inner ℝ (Ω : E3) (S.normal b : E3) * (u ν).tr b Ω) =
        fun Ω : S2 => inner ℝ (Ω : E3) (S.normal b : E3) * (u ν).evenPart.tr b Ω +
          inner ℝ (Ω : E3) (S.normal b : E3) * (u ν).oddPart.tr b Ω := by
      funext Ω; unfold WField.evenPart WField.oddPart evenAng oddAng; ring
    rw [heq]; exact he_int.add ho_int
  have hu_neg_int : Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (S.normal b : E3) * (u ν).tr b (negS2 Ω))
      (sphereSurf.restrict (hemiPlus (S.normal b))) := by
    have heq : (fun Ω : S2 => inner ℝ (Ω : E3) (S.normal b : E3) * (u ν).tr b (negS2 Ω)) =
        fun Ω : S2 => inner ℝ (Ω : E3) (S.normal b : E3) * (u ν).evenPart.tr b Ω -
          inner ℝ (Ω : E3) (S.normal b : E3) * (u ν).oddPart.tr b Ω := by
      funext Ω; unfold WField.evenPart WField.oddPart evenAng oddAng; ring
    rw [heq]; exact he_int.sub ho_int
  exact diffuse_boundary_parity (S.normal b) (S.εw_mem ν b) hu_int hu_neg_int
    (hsol.bc_diffuse ν b hb)

private lemma ml_setIntegral_ΓD_spec_diff {Freq Bdry : Type*} [MeasurableSpace Freq] [MeasurableSpace Bdry]
    (S : CoupledLinearSystem Freq Bdry) (F : Bdry → ℝ)
    (hspec : ∀ b ∈ S.Γ0spec, F b = 0)
    (hint : Integrable F (S.μB.restrict (S.ΓD ∪ S.Γ0diff))) :
    (∫ b in S.ΓH ∪ S.ΓC ∪ S.Γ0spec ∪ S.Γ0diff, F b ∂S.μB) =
      ∫ b in S.ΓD ∪ S.Γ0diff, F b ∂S.μB := by
  have hset : S.ΓH ∪ S.ΓC ∪ S.Γ0spec ∪ S.Γ0diff = (S.ΓD ∪ S.Γ0diff) ∪ S.Γ0spec := by
    unfold CoupledLinearSystem.ΓD
    ext b; simp [or_left_comm, or_comm, or_assoc]
  have hdisj : Disjoint (S.ΓD ∪ S.Γ0diff) S.Γ0spec :=
    Disjoint.union_left S.disjoint_D_spec S.disjoint_spec_diff.symm
  have hspec_zero : (∫ b in S.Γ0spec, F b ∂S.μB) = 0 := by
    rw [setIntegral_congr_fun S.measurableSet_Γ0spec hspec, integral_zero]
  have hspec_int : Integrable F (S.μB.restrict S.Γ0spec) :=
    (integrable_zero _ _ _).congr
      (ae_restrict_of_forall_mem S.measurableSet_Γ0spec (fun b hb => (hspec b hb).symm))
  rw [hset, setIntegral_union hdisj S.measurableSet_Γ0spec hint hspec_int, hspec_zero, add_zero]

private lemma ml_boundary_even_odd_eval {Freq Bdry : Type*} [MeasurableSpace Freq] [MeasurableSpace Bdry]
    (S : CoupledLinearSystem Freq Bdry) {θ : H1Field Bdry} {u : Freq → WField Bdry}
    (hsol : S.WeakSolution θ u) (ν : Freq)
    (f : WField Bdry)
    (hf_even : ∀ b Ω, f.tr b (negS2 Ω) = f.tr b Ω)
    (hf_spec : ∀ b ∈ S.Γ0spec, ∀ Ω, f.tr b (S.reflDir b Ω) = f.tr b Ω)
    (hf_hemi : ∀ b ∈ S.ΓD ∪ S.Γ0diff,
      Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (S.normal b : E3) * f.tr b Ω)
        (sphereSurf.restrict (hemiPlus (S.normal b))) ∧
      Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (S.normal b : E3) *
        (lambertFluct (S.normal b) (f.tr b) Ω) ^ 2)
        (sphereSurf.restrict (hemiPlus (S.normal b))))
    (hwall_avg : Integrable (fun b => 2 * Real.pi * (S.εw ν b / (2 - S.εw ν b)) *
      (lambertAvg (S.normal b) ((u ν).evenPart.tr b) - S.θw b) *
      lambertAvg (S.normal b) (f.tr b)) (S.μB.restrict S.ΓD))
    (hwall_fluct : Integrable (fun b => 2 * ∫ Ω in hemiPlus (S.normal b),
      inner ℝ (Ω : E3) (S.normal b : E3) *
      lambertFluct (S.normal b) ((u ν).evenPart.tr b) Ω *
      lambertFluct (S.normal b) (f.tr b) Ω ∂sphereSurf)
      (S.μB.restrict (S.ΓD ∪ S.Γ0diff))) :
    (∫ b in S.ΓH ∪ S.ΓC ∪ S.Γ0spec ∪ S.Γ0diff,
      ∫ Ω : S2, inner ℝ (Ω : E3) (S.normal b : E3) * f.tr b Ω *
        (u ν).oddPart.tr b Ω ∂sphereSurf ∂S.μB) =
    (∫ b in S.ΓD, 2 * Real.pi * (S.εw ν b / (2 - S.εw ν b)) *
      (lambertAvg (S.normal b) ((u ν).evenPart.tr b) - S.θw b) *
      lambertAvg (S.normal b) (f.tr b) ∂S.μB) +
    (∫ b in S.ΓD ∪ S.Γ0diff, 2 * ∫ Ω in hemiPlus (S.normal b),
      inner ℝ (Ω : E3) (S.normal b : E3) *
      lambertFluct (S.normal b) ((u ν).evenPart.tr b) Ω *
      lambertFluct (S.normal b) (f.tr b) Ω ∂sphereSurf ∂S.μB) := by
  let g1 : Bdry → ℝ := fun b =>
    2 * Real.pi * (S.εw ν b / (2 - S.εw ν b)) *
      (lambertAvg (S.normal b) ((u ν).evenPart.tr b) - S.θw b) *
      lambertAvg (S.normal b) (f.tr b)
  let g2 : Bdry → ℝ := fun b =>
    2 * ∫ Ω in hemiPlus (S.normal b),
      inner ℝ (Ω : E3) (S.normal b : E3) *
      lambertFluct (S.normal b) ((u ν).evenPart.tr b) Ω *
      lambertFluct (S.normal b) (f.tr b) Ω ∂sphereSurf
  have hg1_diff : ∀ b ∈ S.Γ0diff, g1 b = 0 := by
    intro b hb
    dsimp only [g1]
    rw [S.εw_diff_zero ν b hb]
    ring
  have hg1_union : Integrable g1 (S.μB.restrict (S.ΓD ∪ S.Γ0diff)) := by
    have h0 : Integrable g1 (S.μB.restrict S.Γ0diff) :=
      (integrable_zero _ _ _).congr
        (ae_restrict_of_forall_mem S.measurableSet_Γ0diff (fun b hb => (hg1_diff b hb).symm))
    exact IntegrableOn.union hwall_avg h0
  have hpoint : ∀ b ∈ S.ΓD ∪ S.Γ0diff,
      (∫ Ω : S2, inner ℝ (Ω : E3) (S.normal b : E3) * f.tr b Ω *
        (u ν).oddPart.tr b Ω ∂sphereSurf) = g1 b + g2 b := by
    intro b hb
    have hprod := ml_integrable_hemi_prod (S.normal b)
      (hf_hemi b hb).1 (hf_hemi b hb).2
      (hsol.dual_adm.hint_hemi ν b hb).1 (hsol.dual_adm.hint_hemi ν b hb).2
    have hsp := ml_integrable_sphere_even_odd (S.normal b)
      (hf_even b) (hsol.dual_adm.hodd_tr ν b) hprod.1
    rw [integral_sphere_even_odd (S.normal b) (hf_even b) (hsol.dual_adm.hodd_tr ν b) hsp,
      integral_hemiPlus_orthog (S.normal b) (hf_hemi b hb).1
        (hsol.dual_adm.hint_hemi ν b hb).1 hprod.1]
    have hpar := ml_sol_diffuse_parity S hsol ν hb
    have hε := S.εw_mem ν b
    have h2ε : 2 - S.εw ν b ≠ 0 := by linarith [hε.2]
    have havg : lambertAvg (S.normal b) ((u ν).oddPart.tr b) =
        (S.εw ν b / (2 - S.εw ν b)) *
          (lambertAvg (S.normal b) ((u ν).evenPart.tr b) - S.θw b) := by
      have h1 := hpar.1
      field_simp [h2ε]
      linarith
    have hfl : (∫ Ω in hemiPlus (S.normal b),
        inner ℝ (Ω : E3) (S.normal b : E3) *
        lambertFluct (S.normal b) (f.tr b) Ω *
        lambertFluct (S.normal b) ((u ν).oddPart.tr b) Ω ∂sphereSurf) =
        ∫ Ω in hemiPlus (S.normal b),
        inner ℝ (Ω : E3) (S.normal b : E3) *
        lambertFluct (S.normal b) ((u ν).evenPart.tr b) Ω *
        lambertFluct (S.normal b) (f.tr b) Ω ∂sphereSurf := by
      apply setIntegral_congr_fun (ml_hemi_meas (S.normal b))
      intro Ω hΩ
      dsimp only
      rw [hpar.2 Ω hΩ]
      ring
    rw [havg, hfl]
    dsimp only [g1, g2]
    ring
  have hmeas_union : MeasurableSet (S.ΓD ∪ S.Γ0diff) :=
    (S.measurableSet_ΓH.union S.measurableSet_ΓC).union S.measurableSet_Γ0diff
  have hint_union : Integrable (fun b => ∫ Ω : S2,
      inner ℝ (Ω : E3) (S.normal b : E3) * f.tr b Ω *
        (u ν).oddPart.tr b Ω ∂sphereSurf) (S.μB.restrict (S.ΓD ∪ S.Γ0diff)) :=
    (hg1_union.add hwall_fluct).congr
      (ae_restrict_of_forall_mem hmeas_union (fun b hb => (hpoint b hb).symm))
  have hspec0 : ∀ b ∈ S.Γ0spec, (∫ Ω : S2,
      inner ℝ (Ω : E3) (S.normal b : E3) * f.tr b Ω *
        (u ν).oddPart.tr b Ω ∂sphereSurf) = 0 := by
    intro b hb
    exact ml_integral_sphere_specular_zero (S.normal b) (S.reflDir b)
      (S.reflDir_val b) (hf_spec b hb) (hsol.dual_adm.hspec ν b hb)
  rw [ml_setIntegral_ΓD_spec_diff S _ hspec0 hint_union,
    setIntegral_congr_fun hmeas_union hpoint,
    integral_add hg1_union hwall_fluct]
  have hg1_eq : (∫ b in S.ΓD ∪ S.Γ0diff, g1 b ∂S.μB) = ∫ b in S.ΓD, g1 b ∂S.μB := by
    have h0 : Integrable g1 (S.μB.restrict S.Γ0diff) :=
      (integrable_zero _ _ _).congr
        (ae_restrict_of_forall_mem S.measurableSet_Γ0diff (fun b hb => (hg1_diff b hb).symm))
    have hdd : Disjoint S.ΓD S.Γ0diff := S.disjoint_D_diff
    rw [setIntegral_union hdd S.measurableSet_Γ0diff hwall_avg h0,
      setIntegral_congr_fun S.measurableSet_Γ0diff hg1_diff, integral_zero, add_zero]
  rw [hg1_eq]

private lemma ml_dual_boundary_eval {Freq Bdry : Type*} [MeasurableSpace Freq] [MeasurableSpace Bdry]
    (S : CoupledLinearSystem Freq Bdry) {θ : H1Field Bdry} {u : Freq → WField Bdry}
    (hsol : S.WeakSolution θ u) (ν : Freq)
    {qc : E3 → E3} {ut : Freq → WField Bdry} {r : Freq → E3 → S2 → ℝ}
    (hadm : S.DualAdmissible qc ut r)
    (hwall_avg : Integrable (fun b => 2 * Real.pi * ((2 - S.εw ν b) / S.εw ν b) *
      lambertAvg (S.normal b) ((u ν).oddPart.tr b) *
      lambertAvg (S.normal b) ((ut ν).tr b))
      (S.μB.restrict (S.ΓD ∩ {b | 0 < S.εw ν b})))
    (hwall_fluct : Integrable (fun b => 2 * ∫ Ω in hemiPlus (S.normal b),
      inner ℝ (Ω : E3) (S.normal b : E3) *
      lambertFluct (S.normal b) ((u ν).oddPart.tr b) Ω *
      lambertFluct (S.normal b) ((ut ν).tr b) Ω ∂sphereSurf)
      (S.μB.restrict (S.ΓD ∪ S.Γ0diff))) :
    (∫ b in S.ΓH ∪ S.ΓC ∪ S.Γ0spec ∪ S.Γ0diff,
      ∫ Ω : S2, inner ℝ (Ω : E3) (S.normal b : E3) *
        ((u ν).evenPart.tr b Ω - θ.tr b) * (ut ν).tr b Ω ∂sphereSurf ∂S.μB) =
    (∫ b in S.ΓD ∩ {b | 0 < S.εw ν b}, 2 * Real.pi * ((2 - S.εw ν b) / S.εw ν b) *
      lambertAvg (S.normal b) ((u ν).oddPart.tr b) *
      lambertAvg (S.normal b) ((ut ν).tr b) ∂S.μB) +
    (∫ b in S.ΓD ∪ S.Γ0diff, 2 * ∫ Ω in hemiPlus (S.normal b),
      inner ℝ (Ω : E3) (S.normal b : E3) *
      lambertFluct (S.normal b) ((u ν).oddPart.tr b) Ω *
      lambertFluct (S.normal b) ((ut ν).tr b) Ω ∂sphereSurf ∂S.μB) := by
  let Spos : Set Bdry := S.ΓD ∩ {b | 0 < S.εw ν b}
  let Szero : Set Bdry := (S.ΓD ∩ {b | S.εw ν b = 0}) ∪ S.Γ0diff
  have hmeas_pos : MeasurableSet Spos :=
    (S.measurableSet_ΓH.union S.measurableSet_ΓC).inter
      (measurableSet_lt measurable_const (S.εw_meas ν))
  have hmeas_zero : MeasurableSet Szero :=
    ((S.measurableSet_ΓH.union S.measurableSet_ΓC).inter
      (measurableSet_eq_fun (S.εw_meas ν) measurable_const)).union S.measurableSet_Γ0diff
  have hdisj_pz : Disjoint Spos Szero := by
    rw [Set.disjoint_left]
    rintro b ⟨hbD, hεp⟩ (⟨_, hε0⟩ | hbdiff)
    · have h1 : 0 < S.εw ν b := hεp
      have h2 : S.εw ν b = 0 := hε0
      linarith
    · exact Set.disjoint_left.mp S.disjoint_D_diff hbD hbdiff
  have hunion_pz : S.ΓD ∪ S.Γ0diff = Spos ∪ Szero := by
    ext b
    constructor
    · rintro (hbD | hbdiff)
      · have hε := (S.εw_mem ν b).1
        rcases eq_or_lt_of_le hε with h0 | hp
        · exact Or.inr (Or.inl ⟨hbD, h0.symm⟩)
        · exact Or.inl ⟨hbD, hp⟩
      · exact Or.inr (Or.inr hbdiff)
    · rintro (⟨hbD, _⟩ | ⟨hbD, _⟩ | hbdiff)
      · exact Or.inl hbD
      · exact Or.inl hbD
      · exact Or.inr hbdiff
  let g1 : Bdry → ℝ := fun b =>
    if 0 < S.εw ν b then
      2 * Real.pi * ((2 - S.εw ν b) / S.εw ν b) *
        lambertAvg (S.normal b) ((u ν).oddPart.tr b) *
        lambertAvg (S.normal b) ((ut ν).tr b)
    else 0
  let g2 : Bdry → ℝ := fun b =>
    2 * ∫ Ω in hemiPlus (S.normal b),
      inner ℝ (Ω : E3) (S.normal b : E3) *
      lambertFluct (S.normal b) ((u ν).oddPart.tr b) Ω *
      lambertFluct (S.normal b) ((ut ν).tr b) Ω ∂sphereSurf
  have hg1_pos : Integrable g1 (S.μB.restrict Spos) := by
    refine hwall_avg.congr (ae_restrict_of_forall_mem hmeas_pos ?_)
    intro b hb
    dsimp only [g1]
    have hεp : 0 < S.εw ν b := hb.2
    rw [if_pos hεp]
  have hg1_zero : ∀ b ∈ Szero, g1 b = 0 := by
    intro b hb
    dsimp only [g1]
    rcases hb with ⟨_, hε0⟩ | hbdiff
    · have h0 : S.εw ν b = 0 := hε0
      rw [if_neg (by linarith)]
    · rw [S.εw_diff_zero ν b hbdiff, if_neg (lt_irrefl _)]
  have hg1_zero_int : Integrable g1 (S.μB.restrict Szero) :=
    (integrable_zero _ _ _).congr
      (ae_restrict_of_forall_mem hmeas_zero (fun b hb => (hg1_zero b hb).symm))
  have hg1_union : Integrable g1 (S.μB.restrict (S.ΓD ∪ S.Γ0diff)) := by
    rw [hunion_pz]
    exact IntegrableOn.union hg1_pos hg1_zero_int
  have hpoint : ∀ b ∈ S.ΓD ∪ S.Γ0diff,
      (∫ Ω : S2, inner ℝ (Ω : E3) (S.normal b : E3) *
        ((u ν).evenPart.tr b Ω - θ.tr b) * (ut ν).tr b Ω ∂sphereSurf) = g1 b + g2 b := by
    intro b hb
    have hw_int : Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (S.normal b : E3))
        (sphereSurf.restrict (hemiPlus (S.normal b))) :=
      (ml_sphere_integrable (continuous_subtypeVal.inner continuous_const)).restrict
    have hshift1 : Integrable (fun Ω : S2 =>
        inner ℝ (Ω : E3) (S.normal b : E3) * ((u ν).evenPart.tr b Ω - θ.tr b))
        (sphereSurf.restrict (hemiPlus (S.normal b))) := by
      have heq : (fun Ω : S2 => inner ℝ (Ω : E3) (S.normal b : E3) * ((u ν).evenPart.tr b Ω - θ.tr b)) =
          fun Ω : S2 => inner ℝ (Ω : E3) (S.normal b : E3) * (u ν).evenPart.tr b Ω -
            θ.tr b * inner ℝ (Ω : E3) (S.normal b : E3) := by funext Ω; ring
      rw [heq]
      exact (hsol.primal_adm.hint_hemi ν b hb).1.sub (hw_int.const_mul _)
    have hshift2 : Integrable (fun Ω : S2 =>
        inner ℝ (Ω : E3) (S.normal b : E3) *
          (lambertFluct (S.normal b) (fun ω => (u ν).evenPart.tr b ω - θ.tr b) Ω) ^ 2)
        (sphereSurf.restrict (hemiPlus (S.normal b))) := by
      have heq : (fun Ω : S2 => inner ℝ (Ω : E3) (S.normal b : E3) *
          (lambertFluct (S.normal b) (fun ω => (u ν).evenPart.tr b ω - θ.tr b) Ω) ^ 2) =
          fun Ω : S2 => inner ℝ (Ω : E3) (S.normal b : E3) *
            (lambertFluct (S.normal b) ((u ν).evenPart.tr b) Ω) ^ 2 := by
        funext Ω
        rw [ml_lambertFluct_sub_const (S.normal b) (θ.tr b) (hsol.primal_adm.hint_hemi ν b hb).1]
      rw [heq]
      exact (hsol.primal_adm.hint_hemi ν b hb).2
    have hprod := ml_integrable_hemi_prod (S.normal b) hshift1 hshift2
      (hadm.hint_hemi ν b hb).1 (hadm.hint_hemi ν b hb).2
    have hev : ∀ Ω, (u ν).evenPart.tr b (negS2 Ω) - θ.tr b = (u ν).evenPart.tr b Ω - θ.tr b := by
      intro Ω; rw [hsol.primal_adm.heven_tr ν b Ω]
    have hsp := ml_integrable_sphere_even_odd (S.normal b) hev (hadm.hodd_tr ν b) hprod.1
    rw [integral_sphere_even_odd (S.normal b) hev (hadm.hodd_tr ν b) hsp,
      integral_hemiPlus_orthog (S.normal b) hshift1 (hadm.hint_hemi ν b hb).1 hprod.1]
    have hpar := ml_sol_diffuse_parity S hsol ν hb
    have hfl : (∫ Ω in hemiPlus (S.normal b),
        inner ℝ (Ω : E3) (S.normal b : E3) *
        lambertFluct (S.normal b) (fun ω => (u ν).evenPart.tr b ω - θ.tr b) Ω *
        lambertFluct (S.normal b) ((ut ν).tr b) Ω ∂sphereSurf) =
        ∫ Ω in hemiPlus (S.normal b),
        inner ℝ (Ω : E3) (S.normal b : E3) *
        lambertFluct (S.normal b) ((u ν).oddPart.tr b) Ω *
        lambertFluct (S.normal b) ((ut ν).tr b) Ω ∂sphereSurf := by
      apply setIntegral_congr_fun (ml_hemi_meas (S.normal b))
      intro Ω hΩ
      dsimp only
      rw [ml_lambertFluct_sub_const (S.normal b) (θ.tr b) (hsol.primal_adm.hint_hemi ν b hb).1,
        ← hpar.2 Ω hΩ]
    rw [hfl, ml_lambertAvg_sub_const (S.normal b) (θ.tr b) (hsol.primal_adm.hint_hemi ν b hb).1]
    have hterm1 : 2 * (Real.pi * (lambertAvg (S.normal b) ((u ν).evenPart.tr b) - θ.tr b) *
        lambertAvg (S.normal b) ((ut ν).tr b)) = g1 b := by
      rw [hunion_pz] at hb
      rcases hb with ⟨hbD, hεp⟩ | hb0
      · dsimp only [g1]
        have hεp' : 0 < S.εw ν b := hεp
        rw [if_pos hεp', S.H1bc_tr θ hsol.hθ b hbD]
        have h1 := hpar.1
        have hεne : S.εw ν b ≠ 0 := ne_of_gt hεp'
        have hquot : ((2 - S.εw ν b) / S.εw ν b) * lambertAvg (S.normal b) ((u ν).oddPart.tr b) =
            lambertAvg (S.normal b) ((u ν).evenPart.tr b) - S.θw b := by
          field_simp [hεne]; linarith
        calc 2 * (Real.pi * (lambertAvg (S.normal b) ((u ν).evenPart.tr b) - S.θw b) *
              lambertAvg (S.normal b) ((ut ν).tr b))
            = 2 * (Real.pi * (((2 - S.εw ν b) / S.εw ν b) *
                lambertAvg (S.normal b) ((u ν).oddPart.tr b)) *
                lambertAvg (S.normal b) ((ut ν).tr b)) := by rw [hquot]
          _ = 2 * Real.pi * ((2 - S.εw ν b) / S.εw ν b) *
                lambertAvg (S.normal b) ((u ν).oddPart.tr b) *
                lambertAvg (S.normal b) ((ut ν).tr b) := by ring
      · rw [hg1_zero b hb0, hadm.hmirror ν b hb0]
        ring
    dsimp only [g2]
    linarith [hterm1]
  have hmeas_union : MeasurableSet (S.ΓD ∪ S.Γ0diff) :=
    (S.measurableSet_ΓH.union S.measurableSet_ΓC).union S.measurableSet_Γ0diff
  have hint_union : Integrable (fun b => ∫ Ω : S2,
      inner ℝ (Ω : E3) (S.normal b : E3) *
        ((u ν).evenPart.tr b Ω - θ.tr b) * (ut ν).tr b Ω ∂sphereSurf)
      (S.μB.restrict (S.ΓD ∪ S.Γ0diff)) :=
    (hg1_union.add hwall_fluct).congr
      (ae_restrict_of_forall_mem hmeas_union (fun b hb => (hpoint b hb).symm))
  have hspec0 : ∀ b ∈ S.Γ0spec, (∫ Ω : S2,
      inner ℝ (Ω : E3) (S.normal b : E3) *
        ((u ν).evenPart.tr b Ω - θ.tr b) * (ut ν).tr b Ω ∂sphereSurf) = 0 := by
    intro b hb
    exact ml_integral_sphere_specular_zero (S.normal b) (S.reflDir b) (S.reflDir_val b)
      (fun Ω : S2 => by rw [hsol.primal_adm.hspec ν b hb Ω]) (hadm.hspec ν b hb)
  rw [ml_setIntegral_ΓD_spec_diff S _ hspec0 hint_union,
    setIntegral_congr_fun hmeas_union hpoint,
    integral_add hg1_union hwall_fluct]
  have hg1_eq : (∫ b in S.ΓD ∪ S.Γ0diff, g1 b ∂S.μB) =
      ∫ b in Spos, 2 * Real.pi * ((2 - S.εw ν b) / S.εw ν b) *
        lambertAvg (S.normal b) ((u ν).oddPart.tr b) *
        lambertAvg (S.normal b) ((ut ν).tr b) ∂S.μB := by
    rw [hunion_pz, setIntegral_union hdisj_pz hmeas_zero hg1_pos hg1_zero_int,
      setIntegral_congr_fun hmeas_zero hg1_zero, integral_zero, add_zero]
    apply setIntegral_congr_fun hmeas_pos
    intro b hb
    dsimp only [g1]
    have hεp : 0 < S.εw ν b := hb.2
    rw [if_pos hεp]
  rw [hg1_eq]

/-! ## Master Lemma 0(1): Primal Minimum Principle -/

/-- **Master Lemma 0(1) (`lem:master`, eq. `eq:primal_min`): Primal minimum principle.**
For any weak solution `(θ, u)` of a `CoupledLinearSystem`, the coupled conductance equals the
primal functional `J_P` at `(θ, u⁺, -C_-^{1/2} u⁻)` and minimizes `J_P` over all admissible
primal triples `(θ̃, ũ⁺, ṽ) ∈ A_P`. Moreover, any attaining minimizer satisfies `∇θ̃ = ∇θ` a.e.
on `Ω`, `ṽ_ν = -C_{ν,-}^{1/2} u_ν⁻` a.e., and `ũ⁺ - u⁺ ∈ N_0` (zero-dissipation nullspace). -/
theorem master_lemma_primal {Freq Bdry : Type*} [MeasurableSpace Freq] [MeasurableSpace Bdry]
    (S : CoupledLinearSystem Freq Bdry)
    (θ : H1Field Bdry) (u : Freq → WField Bdry) (hsol : S.WeakSolution θ u)
    (hprimal_int : ∀ (θt : H1Field Bdry) (ut : Freq → WField Bdry) (vt : Freq → E3 → S2 → ℝ),
      S.PrimalAdmissible θt ut vt →
      let η := H1Field.sub θt θ
      let uP := fun ν => (u ν).evenPart
      let uM := fun ν => (u ν).oddPart
      let h := fun ν => WField.sub (ut ν) (uP ν)
      let vSol := fun ν x Ω => -S.CsqrtM ν x ((uM ν).val x) Ω
      (∀ ν, ∀ x ∈ S.Ω,
        Integrable (fun Ω : S2 => vt ν x Ω * vSol ν x Ω) sphereSurf ∧
        Integrable (fun Ω : S2 => (ut ν).val x Ω) sphereSurf ∧
        Integrable (fun Ω : S2 => (uM ν).val x Ω) sphereSurf ∧
        Integrable (fun Ω : S2 => (ut ν).val x Ω * (uP ν).val x Ω) sphereSurf ∧
        Integrable (fun Ω : S2 => S.Pscat ν x ((ut ν).val x) Ω) sphereSurf ∧
        Integrable (fun Ω : S2 => (ut ν).val x Ω * S.Pscat ν x ((uP ν).val x) Ω) sphereSurf ∧
        Integrable (fun Ω : S2 => (uP ν).val x Ω * S.Pscat ν x ((ut ν).val x) Ω) sphereSurf ∧
        Integrable (fun Ω : S2 => (h ν).stream x Ω * (uM ν).val x Ω) sphereSurf) ∧
      (∀ ν,
        Integrable (fun x => ∫ Ω : S2, (h ν).stream x Ω * (uM ν).val x Ω ∂sphereSurf)
          (volume.restrict S.Ω) ∧
        Integrable (fun x => S.σs ν x * ∫ Ω : S2,
          (h ν).val x Ω * ((uP ν).val x Ω - S.Pscat ν x ((uP ν).val x) Ω) ∂sphereSurf)
          (volume.restrict S.Ω) ∧
        Integrable (fun x => S.κ ν x * ∫ Ω : S2,
          (h ν).val x Ω * ((uP ν).val x Ω - θ.val x) ∂sphereSurf)
          (volume.restrict S.Ω) ∧
        Integrable (fun x => S.κ ν x * ∫ Ω : S2,
          η.val x * (θ.val x - (uP ν).val x Ω) ∂sphereSurf)
          (volume.restrict S.Ω) ∧
        Integrable (fun b => 2 * Real.pi * (S.εw ν b / (2 - S.εw ν b)) *
          (lambertAvg (S.normal b) ((uP ν).tr b) - S.θw b) *
          lambertAvg (S.normal b) ((h ν).tr b)) (S.μB.restrict S.ΓD) ∧
        Integrable (fun b => 2 * ∫ Ω in hemiPlus (S.normal b),
          inner ℝ (Ω : E3) (S.normal b : E3) *
          lambertFluct (S.normal b) ((uP ν).tr b) Ω *
          lambertFluct (S.normal b) ((h ν).tr b) Ω ∂sphereSurf)
          (S.μB.restrict (S.ΓD ∪ S.Γ0diff))) ∧
      Integrable (fun ν => S.w ν * ∫ x in S.Ω, S.κ ν x *
        ∫ Ω : S2, η.val x * (θ.val x - (uP ν).val x Ω) ∂sphereSurf) S.μF) :
    let vSol : Freq → E3 → S2 → ℝ := fun ν x Ω => -S.CsqrtM ν x ((u ν).oddPart.val x) Ω
    S.Gcoupled θ u = S.JP θ (fun ν => (u ν).evenPart) vSol ∧
    (∀ θt ut vt, S.PrimalAdmissible θt ut vt → S.Gcoupled θ u ≤ S.JP θt ut vt) ∧
    (∀ θt ut vt, S.PrimalAdmissible θt ut vt → S.JP θt ut vt = S.Gcoupled θ u →
      (∀ᵐ x ∂(volume.restrict S.Ω), θt.grad x = θ.grad x) ∧
      (∀ᵐ ν ∂S.μF, ∀ᵐ x ∂(volume.restrict S.Ω), ∀ᵐ Ω ∂sphereSurf, vt ν x Ω = vSol ν x Ω) ∧
      S.InNullspace (fun ν => WField.sub (ut ν) (u ν).evenPart)) := by
  intro vSol
  let uP : Freq → WField Bdry := fun ν => (u ν).evenPart
  let uM : Freq → WField Bdry := fun ν => (u ν).oddPart
  haveI : IsFiniteMeasure sphereSurf := ml_sphere_finite
  have hsol_int := hprimal_int θ uP vSol hsol.primal_adm
  -- Part 1: Gcoupled θ u = JP θ uP vSol
  have hGeq : S.Gcoupled θ u = S.JP θ uP vSol := by
    have hcond_eq : (∫ x in S.Ω, -inner ℝ (θ.grad x) (-matApply (S.kc x) (θ.grad x))) = S.Econd θ := by
      unfold CoupledLinearSystem.Econd
      apply setIntegral_congr_fun S.measurableSet_Ω
      intro x _
      dsimp only
      rw [inner_neg_right, neg_neg, ml_inner_matApply]
      rfl
    have hfreq_eq : ∀ ν,
        (∫ x in S.Ω, ∫ Ω : S2, (-inner ℝ (Ω : E3) (θ.grad x)) * (uM ν).val x Ω ∂sphereSurf) =
        S.EradFreq θ (uP ν) (vSol ν) ν := by
      intro ν
      let f : WField Bdry := WField.sub (uP ν) θ.toWField
      have hfW : S.IsW f := S.IsW_sub _ _ (hsol.primal_adm.hu ν) (S.IsW_liftH1 θ (Or.inl hsol.hθ))
      have hgreen := S.transport_green f (uM ν) hfW (hsol.dual_adm.hu ν)
      -- Evaluate RHS of transport_green = Bwall ν (uP ν)
      have htr_eq : ∀ b Ω, f.tr b Ω = (uP ν).tr b Ω - θ.tr b := fun _ _ => rfl
      have hwall_eq : (∫ b in S.ΓH ∪ S.ΓC ∪ S.Γ0spec ∪ S.Γ0diff,
          ∫ Ω : S2, inner ℝ (Ω : E3) (S.normal b : E3) * f.tr b Ω *
            (uM ν).tr b Ω ∂sphereSurf ∂S.μB) = S.Bwall ν (uP ν) := by
        have hf_even : ∀ b Ω, f.tr b (negS2 Ω) = f.tr b Ω := fun b Ω => by
          dsimp only [f, WField.sub, H1Field.toWField]; rw [hsol.primal_adm.heven_tr ν b Ω]
        have hf_spec : ∀ b ∈ S.Γ0spec, ∀ Ω, f.tr b (S.reflDir b Ω) = f.tr b Ω := fun b hb Ω => by
          dsimp only [f, WField.sub, H1Field.toWField]; rw [hsol.primal_adm.hspec ν b hb Ω]
        have hf_hemi : ∀ b ∈ S.ΓD ∪ S.Γ0diff,
            Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (S.normal b : E3) * f.tr b Ω)
              (sphereSurf.restrict (hemiPlus (S.normal b))) ∧
            Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (S.normal b : E3) *
              (lambertFluct (S.normal b) (f.tr b) Ω) ^ 2)
              (sphereSurf.restrict (hemiPlus (S.normal b))) := by
          intro b hb
          have hw_int : Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (S.normal b : E3))
              (sphereSurf.restrict (hemiPlus (S.normal b))) :=
            (ml_sphere_integrable (continuous_subtypeVal.inner continuous_const)).restrict
          constructor
          · have heq : (fun Ω : S2 => inner ℝ (Ω : E3) (S.normal b : E3) * f.tr b Ω) =
                fun Ω : S2 => inner ℝ (Ω : E3) (S.normal b : E3) * (uP ν).tr b Ω -
                  θ.tr b * inner ℝ (Ω : E3) (S.normal b : E3) := by
              funext Ω; dsimp only [f, WField.sub, H1Field.toWField]; ring
            rw [heq]; exact (hsol.primal_adm.hint_hemi ν b hb).1.sub (hw_int.const_mul _)
          · have heq : (fun Ω : S2 => inner ℝ (Ω : E3) (S.normal b : E3) *
                (lambertFluct (S.normal b) (f.tr b) Ω) ^ 2) =
                fun Ω : S2 => inner ℝ (Ω : E3) (S.normal b : E3) *
                  (lambertFluct (S.normal b) ((uP ν).tr b) Ω) ^ 2 := by
              funext Ω
              dsimp only [f, WField.sub, H1Field.toWField]
              rw [ml_lambertFluct_sub_const (S.normal b) (θ.tr b) (hsol.primal_adm.hint_hemi ν b hb).1]
            rw [heq]; exact (hsol.primal_adm.hint_hemi ν b hb).2
        have havg_congr : ∀ b ∈ S.ΓD,
            2 * Real.pi * (S.εw ν b / (2 - S.εw ν b)) *
              (lambertAvg (S.normal b) ((uP ν).tr b) - S.θw b) *
              lambertAvg (S.normal b) (f.tr b) =
            2 * Real.pi * (S.εw ν b / (2 - S.εw ν b)) *
              (lambertAvg (S.normal b) ((uP ν).tr b) - S.θw b) ^ 2 := by
          intro b hb
          dsimp only [f, WField.sub, H1Field.toWField]
          rw [ml_lambertAvg_sub_const (S.normal b) (θ.tr b)
            (hsol.primal_adm.hint_hemi ν b (Or.inl hb)).1, S.H1bc_tr θ hsol.hθ b hb]
          ring
        have hfl_congr : ∀ b ∈ S.ΓD ∪ S.Γ0diff,
            2 * (∫ Ω in hemiPlus (S.normal b),
              inner ℝ (Ω : E3) (S.normal b : E3) *
              lambertFluct (S.normal b) ((uP ν).tr b) Ω *
              lambertFluct (S.normal b) (f.tr b) Ω ∂sphereSurf) =
            2 * ∫ Ω in hemiPlus (S.normal b),
              inner ℝ (Ω : E3) (S.normal b : E3) *
              (lambertFluct (S.normal b) ((uP ν).tr b) Ω) ^ 2 ∂sphereSurf := by
          intro b hb
          congr 1
          apply setIntegral_congr_fun (ml_hemi_meas (S.normal b))
          intro Ω _
          dsimp only [f, WField.sub, H1Field.toWField]
          rw [ml_lambertFluct_sub_const (S.normal b) (θ.tr b) (hsol.primal_adm.hint_hemi ν b hb).1]
          ring
        have hmeas_D : MeasurableSet S.ΓD := S.measurableSet_ΓH.union S.measurableSet_ΓC
        have hmeas_U : MeasurableSet (S.ΓD ∪ S.Γ0diff) := hmeas_D.union S.measurableSet_Γ0diff
        have hwall_avg : Integrable (fun b => 2 * Real.pi * (S.εw ν b / (2 - S.εw ν b)) *
            (lambertAvg (S.normal b) ((uP ν).tr b) - S.θw b) *
            lambertAvg (S.normal b) (f.tr b)) (S.μB.restrict S.ΓD) :=
          (hsol.primal_adm.hint_wall ν).1.congr
            (ae_restrict_of_forall_mem hmeas_D (fun b hb => (havg_congr b hb).symm))
        have hwall_fluct : Integrable (fun b => 2 * ∫ Ω in hemiPlus (S.normal b),
            inner ℝ (Ω : E3) (S.normal b : E3) *
            lambertFluct (S.normal b) ((uP ν).tr b) Ω *
            lambertFluct (S.normal b) (f.tr b) Ω ∂sphereSurf)
            (S.μB.restrict (S.ΓD ∪ S.Γ0diff)) :=
          (hsol.primal_adm.hint_wall ν).2.congr
            (ae_restrict_of_forall_mem hmeas_U (fun b hb => (hfl_congr b hb).symm))
        rw [ml_boundary_even_odd_eval S hsol ν f hf_even hf_spec hf_hemi hwall_avg hwall_fluct,
          setIntegral_congr_fun hmeas_D havg_congr,
          setIntegral_congr_fun hmeas_U hfl_congr]
        rfl
      -- Evaluate LHS of transport_green on S.Ω
      have hbulk_pt : ∀ x ∈ S.Ω,
          (∫ Ω : S2, (f.stream x Ω * (uM ν).val x Ω + f.val x Ω * (uM ν).stream x Ω) ∂sphereSurf) =
          (∫ Ω : S2, (-inner ℝ (Ω : E3) (θ.grad x)) * (uM ν).val x Ω ∂sphereSurf) -
          (∫ Ω : S2, (vSol ν x Ω) ^ 2 ∂sphereSurf) -
          (S.σs ν x * ∫ Ω : S2, (uP ν).val x Ω * ((uP ν).val x Ω - S.Pscat ν x ((uP ν).val x) Ω) ∂sphereSurf) -
          (S.κ ν x * ∫ Ω : S2, ((uP ν).val x Ω - θ.val x) ^ 2 ∂sphereSurf) := by
        intro x hx
        have hxint := hsol_int.1 ν x hx
        have huP_int : Integrable (fun Ω : S2 => (uP ν).val x Ω) sphereSurf := hxint.2.1
        have hPuP_int : Integrable (fun Ω : S2 => S.Pscat ν x ((uP ν).val x) Ω) sphereSurf :=
          hxint.2.2.2.2.1
        have huP_sq_int : Integrable (fun Ω : S2 => ((uP ν).val x Ω) ^ 2) sphereSurf :=
          (hsol.primal_adm.hint_ang ν x).2
        have hdiff_sq_int : Integrable (fun Ω : S2 => ((uP ν).val x Ω - θ.val x) ^ 2) sphereSurf := by
          have heq : (fun Ω : S2 => ((uP ν).val x Ω - θ.val x) ^ 2) =
              fun Ω : S2 => ((uP ν).val x Ω) ^ 2 - (2 * θ.val x) * (uP ν).val x Ω + (θ.val x) ^ 2 := by
            funext Ω; ring
          rw [heq]; exact (huP_sq_int.sub (huP_int.const_mul _)).add (integrable_const _)
        have hscat_int : Integrable (fun Ω : S2 =>
            (uP ν).val x Ω * ((uP ν).val x Ω - S.Pscat ν x ((uP ν).val x) Ω)) sphereSurf :=
          (hsol.primal_adm.hint_scat_ang ν x).1
        have hq_int : Integrable (fun Ω : S2 =>
            (-inner ℝ (Ω : E3) (θ.grad x)) * (uM ν).val x Ω) sphereSurf :=
          ((hsol.dual_adm.hint_Qflux θ hsol.hθ).2.2 ν).2 x
        have hcoll_int : Integrable (fun Ω : S2 =>
            (uM ν).val x Ω * S.Ccoll ν x ((uM ν).val x) Ω) sphereSurf :=
          (hsol.dual_adm.hint_coll_ang ν x).1
        have hC_int : Integrable (fun Ω : S2 =>
            ((uP ν).val x Ω - θ.val x) *
              S.Ccoll ν x (fun ω => (uP ν).val x ω - θ.val x) Ω) sphereSurf := by
          have heq : (fun Ω : S2 => ((uP ν).val x Ω - θ.val x) *
              S.Ccoll ν x (fun ω => (uP ν).val x ω - θ.val x) Ω) =
              fun Ω : S2 => S.κ ν x * ((uP ν).val x Ω - θ.val x) ^ 2 +
                S.σs ν x * ((uP ν).val x Ω * ((uP ν).val x Ω - S.Pscat ν x ((uP ν).val x) Ω) -
                  θ.val x * ((uP ν).val x Ω - S.Pscat ν x ((uP ν).val x) Ω)) := by
            funext Ω
            unfold CoupledLinearSystem.Ccoll
            rw [ml_Pscat_sub_const S ν x ((uP ν).val x) (θ.val x) Ω
              ((hsol.primal_adm.hint_scat_ang ν x).2 Ω)]
            ring
          rw [heq]
          exact (hdiff_sq_int.const_mul _).add
            ((hscat_int.sub ((huP_int.sub hPuP_int).const_mul _)).const_mul _)
        have hrew : (fun Ω : S2 => f.stream x Ω * (uM ν).val x Ω + f.val x Ω * (uM ν).stream x Ω) =
            fun Ω : S2 => ((-inner ℝ (Ω : E3) (θ.grad x)) * (uM ν).val x Ω -
              (uM ν).val x Ω * S.Ccoll ν x ((uM ν).val x) Ω) -
              ((uP ν).val x Ω - θ.val x) *
                S.Ccoll ν x (fun ω => (uP ν).val x ω - θ.val x) Ω := by
          funext Ω
          dsimp only [f, WField.sub, H1Field.toWField]
          rw [ml_sol_even_stream S hsol ν hx Ω, ml_sol_odd_stream S hsol ν hx Ω]
          ring
        rw [hrew, integral_sub (ml_isub hq_int hcoll_int) hC_int, integral_sub hq_int hcoll_int]
        have hv_eq : (∫ Ω : S2, (uM ν).val x Ω * S.Ccoll ν x ((uM ν).val x) Ω ∂sphereSurf) =
            ∫ Ω : S2, (vSol ν x Ω) ^ 2 ∂sphereSurf := by
          have hL2M := hsol.dual_adm.hL2_u ν x
          have hsq := S.CsqrtM_sq ν x ((uM ν).val x) ((uM ν).val x) hL2M hL2M
            (hsol.dual_adm.hodd ν x) (hsol.dual_adm.hodd ν x)
          have hlhs : (∫ Ω : S2, (vSol ν x Ω) ^ 2 ∂sphereSurf) =
              ∫ Ω : S2, S.CsqrtM ν x ((uM ν).val x) Ω * S.CsqrtM ν x ((uM ν).val x) Ω ∂sphereSurf := by
            congr 1; funext Ω; dsimp only [vSol]; ring
          rw [hlhs, hsq]
          have hsym := S.CsqrtM_symm ν x ((uM ν).val x) (S.CsqrtM ν x ((uM ν).val x))
            hL2M (S.CsqrtM_L2 ν x _ hL2M)
          have hsym2 : (∫ Ω : S2, (uM ν).val x Ω * S.Ccoll ν x ((uM ν).val x) Ω ∂sphereSurf) =
              ∫ Ω : S2, (uM ν).val x Ω *
                S.CsqrtM ν x (S.CsqrtM ν x ((uM ν).val x)) Ω ∂sphereSurf := by
            congr 1; funext Ω
            rw [S.CsqrtM_sq_apply ν x ((uM ν).val x) hL2M (hsol.dual_adm.hodd ν x) Ω]
            rfl
          rw [hsym2, ← hsym, hsq]
        have hC_eq : (∫ Ω : S2, ((uP ν).val x Ω - θ.val x) *
              S.Ccoll ν x (fun ω => (uP ν).val x ω - θ.val x) Ω ∂sphereSurf) =
            S.κ ν x * (∫ Ω : S2, ((uP ν).val x Ω - θ.val x) ^ 2 ∂sphereSurf) +
            S.σs ν x * ∫ Ω : S2, (uP ν).val x Ω *
              ((uP ν).val x Ω - S.Pscat ν x ((uP ν).val x) Ω) ∂sphereSurf := by
          have heq : (fun Ω : S2 => ((uP ν).val x Ω - θ.val x) *
              S.Ccoll ν x (fun ω => (uP ν).val x ω - θ.val x) Ω) =
              fun Ω : S2 => S.κ ν x * ((uP ν).val x Ω - θ.val x) ^ 2 +
                S.σs ν x * ((uP ν).val x Ω * ((uP ν).val x Ω - S.Pscat ν x ((uP ν).val x) Ω) -
                  θ.val x * ((uP ν).val x Ω - S.Pscat ν x ((uP ν).val x) Ω)) := by
            funext Ω
            unfold CoupledLinearSystem.Ccoll
            rw [ml_Pscat_sub_const S ν x ((uP ν).val x) (θ.val x) Ω
              ((hsol.primal_adm.hint_scat_ang ν x).2 Ω)]
            ring
          rw [heq, integral_add (ml_imul _ hdiff_sq_int)
              (ml_imul _ (ml_isub hscat_int (ml_imul _ (ml_isub huP_int hPuP_int)))),
            integral_const_mul, integral_const_mul,
            integral_sub hscat_int (ml_imul _ (ml_isub huP_int hPuP_int)),
            integral_const_mul,
            ml_integral_sub_Pscat_zero S ν x ((uP ν).val x) (hsol.primal_adm.hL2_u ν x) huP_int hPuP_int]
          ring
        rw [hv_eq, hC_eq]
        ring
      rw [setIntegral_congr_fun S.measurableSet_Ω hbulk_pt, hwall_eq] at hgreen
      have hq_x := ((hsol.dual_adm.hint_Qflux θ hsol.hθ).2.2 ν).1
      have hv_x := hsol.primal_adm.hint_v ν
      have hsc_x := hsol.primal_adm.hint_scat ν
      have hab_x := hsol.primal_adm.hint_abs ν
      rw [integral_sub (ml_isub (ml_isub hq_x hv_x) hsc_x) hab_x,
        integral_sub (ml_isub hq_x hv_x) hsc_x,
        integral_sub hq_x hv_x] at hgreen
      unfold CoupledLinearSystem.EradFreq
      linarith
    unfold CoupledLinearSystem.Gcoupled CoupledLinearSystem.Qflux
      CoupledLinearSystem.JP CoupledLinearSystem.EradCoup
    rw [hcond_eq]
    congr 1
    congr 1
    funext ν
    rw [hfreq_eq ν]
  -- Core quadratic expansion identity for any PrimalAdmissible (θt, ut, vt):
  have hdiff_id : ∀ (θt : H1Field Bdry) (ut : Freq → WField Bdry) (vt : Freq → E3 → S2 → ℝ)
      (hadm : S.PrimalAdmissible θt ut vt),
      let η := H1Field.sub θt θ
      let h := fun ν => WField.sub (ut ν) (uP ν)
      let w := fun ν x Ω => vt ν x Ω - vSol ν x Ω
      let EradHom : Freq → ℝ := fun ν =>
        (∫ x in S.Ω, ∫ Ω : S2, (w ν x Ω) ^ 2 ∂sphereSurf) +
        (∫ x in S.Ω, S.σs ν x * ∫ Ω : S2,
          (h ν).val x Ω * ((h ν).val x Ω - S.Pscat ν x ((h ν).val x) Ω) ∂sphereSurf) +
        (∫ x in S.Ω, S.κ ν x * ∫ Ω : S2, ((h ν).val x Ω - η.val x) ^ 2 ∂sphereSurf) +
        (∫ b in S.ΓD, 2 * Real.pi * (S.εw ν b / (2 - S.εw ν b)) *
          (lambertAvg (S.normal b) ((h ν).tr b)) ^ 2 ∂S.μB) +
        (∫ b in S.ΓD ∪ S.Γ0diff, 2 * ∫ Ω in hemiPlus (S.normal b),
          inner ℝ (Ω : E3) (S.normal b : E3) *
            (lambertFluct (S.normal b) ((h ν).tr b) Ω) ^ 2 ∂sphereSurf ∂S.μB)
      S.JP θt ut vt - S.JP θ uP vSol = S.Econd η + ∫ ν, S.w ν * EradHom ν ∂S.μF ∧
      Integrable (fun ν => S.w ν * EradHom ν) S.μF ∧
      (∀ ν,
        Integrable (fun x => ∫ Ω : S2, (w ν x Ω) ^ 2 ∂sphereSurf) (volume.restrict S.Ω) ∧
        (∀ x ∈ S.Ω, Integrable (fun Ω : S2 => (w ν x Ω) ^ 2) sphereSurf) ∧
        Integrable (fun x => S.σs ν x * ∫ Ω : S2,
          (h ν).val x Ω * ((h ν).val x Ω - S.Pscat ν x ((h ν).val x) Ω) ∂sphereSurf)
          (volume.restrict S.Ω) ∧
        Integrable (fun x => S.κ ν x * ∫ Ω : S2, ((h ν).val x Ω - η.val x) ^ 2 ∂sphereSurf)
          (volume.restrict S.Ω) ∧
        Integrable (fun b => 2 * Real.pi * (S.εw ν b / (2 - S.εw ν b)) *
          (lambertAvg (S.normal b) ((h ν).tr b)) ^ 2) (S.μB.restrict S.ΓD) ∧
        Integrable (fun b => 2 * ∫ Ω in hemiPlus (S.normal b),
          inner ℝ (Ω : E3) (S.normal b : E3) *
            (lambertFluct (S.normal b) ((h ν).tr b) Ω) ^ 2 ∂sphereSurf)
          (S.μB.restrict (S.ΓD ∪ S.Γ0diff))) := by
    intro θt ut vt hadm η h w EradHom
    have hη : S.IsH10 η := S.H1bc_sub θt θ hadm.hθ hsol.hθ
    have hint_all := hprimal_int θt ut vt hadm
    -- 1. Conduction difference
    have hbilin_int : Integrable (fun x => matBilin (S.kc x) (η.grad x) (θ.grad x))
        (volume.restrict S.Ω) := by
      have heq : (fun x => matBilin (S.kc x) (η.grad x) (θ.grad x)) =
          fun x => (1 / 2 : ℝ) * (matQuad (S.kc x) (θt.grad x) -
            matQuad (S.kc x) (θ.grad x) - matQuad (S.kc x) (η.grad x)) := by
        funext x
        have hq := ml_matQuad_sub (S.kc x) (S.kc_symm x) (θt.grad x) (θ.grad x)
        have hsub : θt.grad x - θ.grad x = η.grad x := rfl
        have hsym := ml_matBilin_symm (S.kc x) (S.kc_symm x) (η.grad x) (θ.grad x)
        have hadd : matBilin (S.kc x) (θt.grad x) (θ.grad x) =
            matBilin (S.kc x) (η.grad x) (θ.grad x) + matQuad (S.kc x) (θ.grad x) := by
          unfold matQuad matBilin
          have h0 : η.grad x 0 = θt.grad x 0 - θ.grad x 0 := rfl
          have h1 : η.grad x 1 = θt.grad x 1 - θ.grad x 1 := rfl
          have h2 : η.grad x 2 = θt.grad x 2 - θ.grad x 2 := rfl
          simp only [Fin.sum_univ_three, h0, h1, h2]
          ring
        rw [hsub] at hq
        linarith
      rw [heq]
      exact ((hadm.hint_cond.sub hsol.primal_adm.hint_cond).sub (S.H10_int η hη)).const_mul _
    have hcond_diff : S.Econd θt - S.Econd θ =
        S.Econd η + 2 * ∫ x in S.Ω, matBilin (S.kc x) (η.grad x) (θ.grad x) := by
      unfold CoupledLinearSystem.Econd
      rw [← integral_sub hadm.hint_cond hsol.primal_adm.hint_cond,
        ← integral_const_mul, ← integral_add (S.H10_int η hη) (ml_imul 2 hbilin_int)]
      apply setIntegral_congr_fun S.measurableSet_Ω
      intro x _
      dsimp only
      have hq := ml_matQuad_sub (S.kc x) (S.kc_symm x) (θt.grad x) (θ.grad x)
      have hsub : θt.grad x - θ.grad x = η.grad x := rfl
      have hadd : matBilin (S.kc x) (θt.grad x) (θ.grad x) =
          matBilin (S.kc x) (η.grad x) (θ.grad x) + matQuad (S.kc x) (θ.grad x) := by
        unfold matQuad matBilin
        have h0 : η.grad x 0 = θt.grad x 0 - θ.grad x 0 := rfl
        have h1 : η.grad x 1 = θt.grad x 1 - θ.grad x 1 := rfl
        have h2 : η.grad x 2 = θt.grad x 2 - θ.grad x 2 := rfl
        simp only [Fin.sum_univ_three, h0, h1, h2]
        ring
      rw [hsub] at hq
      linarith
    -- 2. Per-frequency difference and residual integrabilities
    have hfreq_step : ∀ ν,
        S.EradFreq θt (ut ν) (vt ν) ν - S.EradFreq θ (uP ν) (vSol ν) ν =
          EradHom ν + 2 * ∫ x in S.Ω, S.κ ν x *
            ∫ Ω : S2, η.val x * (θ.val x - (uP ν).val x Ω) ∂sphereSurf ∧
        Integrable (fun x => ∫ Ω : S2, (w ν x Ω) ^ 2 ∂sphereSurf) (volume.restrict S.Ω) ∧
        (∀ x ∈ S.Ω, Integrable (fun Ω : S2 => (w ν x Ω) ^ 2) sphereSurf) ∧
        Integrable (fun x => S.σs ν x * ∫ Ω : S2,
          (h ν).val x Ω * ((h ν).val x Ω - S.Pscat ν x ((h ν).val x) Ω) ∂sphereSurf)
          (volume.restrict S.Ω) ∧
        Integrable (fun x => S.κ ν x * ∫ Ω : S2, ((h ν).val x Ω - η.val x) ^ 2 ∂sphereSurf)
          (volume.restrict S.Ω) ∧
        Integrable (fun b => 2 * Real.pi * (S.εw ν b / (2 - S.εw ν b)) *
          (lambertAvg (S.normal b) ((h ν).tr b)) ^ 2) (S.μB.restrict S.ΓD) ∧
        Integrable (fun b => 2 * ∫ Ω in hemiPlus (S.normal b),
          inner ℝ (Ω : E3) (S.normal b : E3) *
            (lambertFluct (S.normal b) ((h ν).tr b) Ω) ^ 2 ∂sphereSurf)
          (S.μB.restrict (S.ΓD ∪ S.Γ0diff)) := by
      intro ν
      have hν_x := hint_all.2.1 ν
      -- 2a. v-term
      have hw_sq_ang : ∀ x ∈ S.Ω, Integrable (fun Ω : S2 => (w ν x Ω) ^ 2) sphereSurf := by
        intro x hx
        have heq : (fun Ω : S2 => (w ν x Ω) ^ 2) = fun Ω : S2 =>
            (vt ν x Ω) ^ 2 - 2 * (vt ν x Ω * vSol ν x Ω) + (vSol ν x Ω) ^ 2 := by
          funext Ω; dsimp only [w]; ring
        rw [heq]
        exact ((hadm.hint_ang ν x).1.sub ((hint_all.1 ν x hx).1.const_mul 2)).add
          (hsol.primal_adm.hint_ang ν x).1
      have hv_pt : ∀ x ∈ S.Ω,
          (∫ Ω : S2, (vt ν x Ω) ^ 2 ∂sphereSurf) - (∫ Ω : S2, (vSol ν x Ω) ^ 2 ∂sphereSurf) =
          (∫ Ω : S2, (w ν x Ω) ^ 2 ∂sphereSurf) -
          2 * ∫ Ω : S2, (h ν).stream x Ω * (uM ν).val x Ω ∂sphereSurf := by
        intro x hx
        have hcross_int : Integrable (fun Ω : S2 => w ν x Ω * vSol ν x Ω) sphereSurf := by
          have heq : (fun Ω : S2 => w ν x Ω * vSol ν x Ω) =
              fun Ω : S2 => vt ν x Ω * vSol ν x Ω - (vSol ν x Ω) ^ 2 := by
            funext Ω; dsimp only [w]; ring
          rw [heq]
          exact (hint_all.1 ν x hx).1.sub (hsol.primal_adm.hint_ang ν x).1
        have heq : (fun Ω : S2 => (vt ν x Ω) ^ 2 - (vSol ν x Ω) ^ 2) =
            fun Ω : S2 => (w ν x Ω) ^ 2 + 2 * (w ν x Ω * vSol ν x Ω) := by
          funext Ω; dsimp only [w]; ring
        rw [← integral_sub (hadm.hint_ang ν x).1 (hsol.primal_adm.hint_ang ν x).1, heq,
          integral_add (hw_sq_ang x hx) (ml_imul 2 hcross_int), integral_const_mul]
        have hwL2 : IsL2S2 (w ν x) := isL2S2_sub (hadm.hL2_v ν x) (hsol.primal_adm.hL2_v ν x)
        have hsym := S.CsqrtM_symm ν x (w ν x) ((uM ν).val x) hwL2 (hsol.dual_adm.hL2_u ν x)
        have hCw : ∀ Ω, S.CsqrtM ν x (w ν x) Ω = (h ν).stream x Ω := by
          intro Ω
          dsimp only [w, h, WField.sub]
          rw [S.CsqrtM_sub ν x _ _ (hadm.hL2_v ν x) (hsol.primal_adm.hL2_v ν x),
            hadm.hsqrt ν x hx Ω, hsol.primal_adm.hsqrt ν x hx Ω]
        have hneg : (∫ Ω : S2, w ν x Ω * vSol ν x Ω ∂sphereSurf) =
            -(∫ Ω : S2, w ν x Ω * S.CsqrtM ν x ((uM ν).val x) Ω ∂sphereSurf) := by
          rw [← integral_neg]; congr 1; funext Ω; dsimp only [vSol]; ring
        rw [hneg, ← hsym]
        have hrew2 : (∫ Ω : S2, S.CsqrtM ν x (w ν x) Ω * (uM ν).val x Ω ∂sphereSurf) =
            ∫ Ω : S2, (h ν).stream x Ω * (uM ν).val x Ω ∂sphereSurf := by
          congr 1; funext Ω; rw [hCw Ω]
        rw [hrew2]; ring
      have hw_x_int : Integrable (fun x => ∫ Ω : S2, (w ν x Ω) ^ 2 ∂sphereSurf)
          (volume.restrict S.Ω) := by
        refine (ml_iadd (ml_isub (hadm.hint_v ν) (hsol.primal_adm.hint_v ν))
          (ml_imul 2 hν_x.1)).congr (ae_restrict_of_forall_mem S.measurableSet_Ω ?_)
        intro x hx; dsimp only; linarith [hv_pt x hx]
      have hv_diff : (∫ x in S.Ω, ∫ Ω : S2, (vt ν x Ω) ^ 2 ∂sphereSurf) -
          (∫ x in S.Ω, ∫ Ω : S2, (vSol ν x Ω) ^ 2 ∂sphereSurf) =
          (∫ x in S.Ω, ∫ Ω : S2, (w ν x Ω) ^ 2 ∂sphereSurf) -
          2 * ∫ x in S.Ω, ∫ Ω : S2, (h ν).stream x Ω * (uM ν).val x Ω ∂sphereSurf := by
        rw [← integral_sub (hadm.hint_v ν) (hsol.primal_adm.hint_v ν),
          setIntegral_congr_fun S.measurableSet_Ω hv_pt,
          integral_sub hw_x_int (ml_imul 2 hν_x.1), integral_const_mul]
      -- 2b. Scattering term
      have hsc_pt : ∀ x ∈ S.Ω,
          S.σs ν x * (∫ Ω : S2, (ut ν).val x Ω * ((ut ν).val x Ω - S.Pscat ν x ((ut ν).val x) Ω) ∂sphereSurf) -
          S.σs ν x * (∫ Ω : S2, (uP ν).val x Ω * ((uP ν).val x Ω - S.Pscat ν x ((uP ν).val x) Ω) ∂sphereSurf) =
          S.σs ν x * (∫ Ω : S2, (h ν).val x Ω * ((h ν).val x Ω - S.Pscat ν x ((h ν).val x) Ω) ∂sphereSurf) +
          2 * (S.σs ν x * ∫ Ω : S2, (h ν).val x Ω * ((uP ν).val x Ω - S.Pscat ν x ((uP ν).val x) Ω) ∂sphereSurf) := by
        intro x hx
        have hxi := hint_all.1 ν x hx
        have h1 : Integrable (fun Ω : S2 => (ut ν).val x Ω * ((ut ν).val x Ω - S.Pscat ν x ((ut ν).val x) Ω)) sphereSurf :=
          (hadm.hint_scat_ang ν x).1
        have h2 : Integrable (fun Ω : S2 => (uP ν).val x Ω * ((uP ν).val x Ω - S.Pscat ν x ((uP ν).val x) Ω)) sphereSurf :=
          (hsol.primal_adm.hint_scat_ang ν x).1
        have hutP : Integrable (fun Ω : S2 => (ut ν).val x Ω * S.Pscat ν x ((ut ν).val x) Ω) sphereSurf := by
          have heq : (fun Ω : S2 => (ut ν).val x Ω * S.Pscat ν x ((ut ν).val x) Ω) =
              fun Ω : S2 => ((ut ν).val x Ω) ^ 2 -
                (ut ν).val x Ω * ((ut ν).val x Ω - S.Pscat ν x ((ut ν).val x) Ω) := by
            funext Ω; ring
          rw [heq]; exact (hadm.hint_ang ν x).2.sub h1
        have huPP : Integrable (fun Ω : S2 => (uP ν).val x Ω * S.Pscat ν x ((uP ν).val x) Ω) sphereSurf := by
          have heq : (fun Ω : S2 => (uP ν).val x Ω * S.Pscat ν x ((uP ν).val x) Ω) =
              fun Ω : S2 => ((uP ν).val x Ω) ^ 2 -
                (uP ν).val x Ω * ((uP ν).val x Ω - S.Pscat ν x ((uP ν).val x) Ω) := by
            funext Ω; ring
          rw [heq]; exact (hsol.primal_adm.hint_ang ν x).2.sub h2
        have hPdiff : ∀ Ω, S.Pscat ν x ((h ν).val x) Ω =
            S.Pscat ν x ((ut ν).val x) Ω - S.Pscat ν x ((uP ν).val x) Ω := fun Ω : S2 =>
          ml_Pscat_sub S ν x ((ut ν).val x) ((uP ν).val x) Ω
            ((hadm.hint_scat_ang ν x).2 Ω) ((hsol.primal_adm.hint_scat_ang ν x).2 Ω)
        have hhh_int : Integrable (fun Ω : S2 => (h ν).val x Ω * ((h ν).val x Ω - S.Pscat ν x ((h ν).val x) Ω)) sphereSurf := by
          have heq : (fun Ω : S2 => (h ν).val x Ω * ((h ν).val x Ω - S.Pscat ν x ((h ν).val x) Ω)) =
              fun Ω : S2 => ((ut ν).val x Ω * ((ut ν).val x Ω - S.Pscat ν x ((ut ν).val x) Ω) +
                (uP ν).val x Ω * ((uP ν).val x Ω - S.Pscat ν x ((uP ν).val x) Ω)) -
                2 * ((ut ν).val x Ω * (uP ν).val x Ω) +
                (ut ν).val x Ω * S.Pscat ν x ((uP ν).val x) Ω +
                (uP ν).val x Ω * S.Pscat ν x ((ut ν).val x) Ω := by
            funext Ω; rw [hPdiff Ω]; dsimp only [h, WField.sub]; ring
          rw [heq]
          exact (((h1.add h2).sub (hxi.2.2.2.1.const_mul 2)).add hxi.2.2.2.2.2.1).add hxi.2.2.2.2.2.2.1
        have hhuP_int : Integrable (fun Ω : S2 => (h ν).val x Ω * ((uP ν).val x Ω - S.Pscat ν x ((uP ν).val x) Ω)) sphereSurf := by
          have heq : (fun Ω : S2 => (h ν).val x Ω * ((uP ν).val x Ω - S.Pscat ν x ((uP ν).val x) Ω)) =
              fun Ω : S2 => (ut ν).val x Ω * (uP ν).val x Ω -
                (ut ν).val x Ω * S.Pscat ν x ((uP ν).val x) Ω -
                (uP ν).val x Ω * ((uP ν).val x Ω - S.Pscat ν x ((uP ν).val x) Ω) := by
            funext Ω; dsimp only [h, WField.sub]; ring
          rw [heq]
          exact (hxi.2.2.2.1.sub hxi.2.2.2.2.2.1).sub h2
        have hsym := S.Pscat_symm ν x ((uP ν).val x) ((ut ν).val x)
          (hsol.primal_adm.hL2_u ν x) (hadm.hL2_u ν x)
        have hsym' : (∫ Ω : S2, (uP ν).val x Ω * S.Pscat ν x ((ut ν).val x) Ω ∂sphereSurf) =
            ∫ Ω : S2, (ut ν).val x Ω * S.Pscat ν x ((uP ν).val x) Ω ∂sphereSurf := by
          unfold CoupledLinearSystem.Pscat
          rw [hsym]
          congr 1; funext Ω; ring
        have hlin : (∫ Ω : S2, (h ν).val x Ω * ((h ν).val x Ω - S.Pscat ν x ((h ν).val x) Ω) ∂sphereSurf) +
            2 * (∫ Ω : S2, (h ν).val x Ω * ((uP ν).val x Ω - S.Pscat ν x ((uP ν).val x) Ω) ∂sphereSurf) =
            (∫ Ω : S2, (ut ν).val x Ω * ((ut ν).val x Ω - S.Pscat ν x ((ut ν).val x) Ω) ∂sphereSurf) -
            (∫ Ω : S2, (uP ν).val x Ω * ((uP ν).val x Ω - S.Pscat ν x ((uP ν).val x) Ω) ∂sphereSurf) := by
          have heq1 : (∫ Ω : S2, (h ν).val x Ω * ((h ν).val x Ω - S.Pscat ν x ((h ν).val x) Ω) ∂sphereSurf) =
              (∫ Ω : S2, (ut ν).val x Ω * ((ut ν).val x Ω - S.Pscat ν x ((ut ν).val x) Ω) ∂sphereSurf) +
              (∫ Ω : S2, (uP ν).val x Ω * ((uP ν).val x Ω - S.Pscat ν x ((uP ν).val x) Ω) ∂sphereSurf) -
              2 * (∫ Ω : S2, (ut ν).val x Ω * (uP ν).val x Ω ∂sphereSurf) +
              (∫ Ω : S2, (ut ν).val x Ω * S.Pscat ν x ((uP ν).val x) Ω ∂sphereSurf) +
              (∫ Ω : S2, (uP ν).val x Ω * S.Pscat ν x ((ut ν).val x) Ω ∂sphereSurf) := by
            have heq : (fun Ω : S2 => (h ν).val x Ω * ((h ν).val x Ω - S.Pscat ν x ((h ν).val x) Ω)) =
                fun Ω : S2 => ((ut ν).val x Ω * ((ut ν).val x Ω - S.Pscat ν x ((ut ν).val x) Ω) +
                  (uP ν).val x Ω * ((uP ν).val x Ω - S.Pscat ν x ((uP ν).val x) Ω)) -
                  2 * ((ut ν).val x Ω * (uP ν).val x Ω) +
                  (ut ν).val x Ω * S.Pscat ν x ((uP ν).val x) Ω +
                  (uP ν).val x Ω * S.Pscat ν x ((ut ν).val x) Ω := by
              funext Ω; rw [hPdiff Ω]; dsimp only [h, WField.sub]; ring
            rw [heq,
              integral_add (ml_iadd (ml_isub (ml_iadd h1 h2) (ml_imul 2 hxi.2.2.2.1)) hxi.2.2.2.2.2.1) hxi.2.2.2.2.2.2.1,
              integral_add (ml_isub (ml_iadd h1 h2) (ml_imul 2 hxi.2.2.2.1)) hxi.2.2.2.2.2.1,
              integral_sub (ml_iadd h1 h2) (ml_imul 2 hxi.2.2.2.1),
              integral_add h1 h2, integral_const_mul]
          have heq2 : (∫ Ω : S2, (h ν).val x Ω * ((uP ν).val x Ω - S.Pscat ν x ((uP ν).val x) Ω) ∂sphereSurf) =
              (∫ Ω : S2, (ut ν).val x Ω * (uP ν).val x Ω ∂sphereSurf) -
              (∫ Ω : S2, (ut ν).val x Ω * S.Pscat ν x ((uP ν).val x) Ω ∂sphereSurf) -
              (∫ Ω : S2, (uP ν).val x Ω * ((uP ν).val x Ω - S.Pscat ν x ((uP ν).val x) Ω) ∂sphereSurf) := by
            have heq : (fun Ω : S2 => (h ν).val x Ω * ((uP ν).val x Ω - S.Pscat ν x ((uP ν).val x) Ω)) =
                fun Ω : S2 => (ut ν).val x Ω * (uP ν).val x Ω -
                  (ut ν).val x Ω * S.Pscat ν x ((uP ν).val x) Ω -
                  (uP ν).val x Ω * ((uP ν).val x Ω - S.Pscat ν x ((uP ν).val x) Ω) := by
              funext Ω; dsimp only [h, WField.sub]; ring
            rw [heq, integral_sub (ml_isub hxi.2.2.2.1 hxi.2.2.2.2.2.1) h2,
              integral_sub hxi.2.2.2.1 hxi.2.2.2.2.2.1]
          rw [heq1, heq2, hsym']
          ring
        linarith [congrArg (fun z => S.σs ν x * z) hlin]
      have hsc_x_int : Integrable (fun x => S.σs ν x * ∫ Ω : S2,
          (h ν).val x Ω * ((h ν).val x Ω - S.Pscat ν x ((h ν).val x) Ω) ∂sphereSurf)
          (volume.restrict S.Ω) := by
        refine (ml_isub (ml_isub (hadm.hint_scat ν) (hsol.primal_adm.hint_scat ν))
          (ml_imul 2 hν_x.2.1)).congr (ae_restrict_of_forall_mem S.measurableSet_Ω ?_)
        intro x hx; dsimp only; linarith [hsc_pt x hx]
      have hsc_diff : (∫ x in S.Ω, S.σs ν x * ∫ Ω : S2,
            (ut ν).val x Ω * ((ut ν).val x Ω - S.Pscat ν x ((ut ν).val x) Ω) ∂sphereSurf) -
          (∫ x in S.Ω, S.σs ν x * ∫ Ω : S2,
            (uP ν).val x Ω * ((uP ν).val x Ω - S.Pscat ν x ((uP ν).val x) Ω) ∂sphereSurf) =
          (∫ x in S.Ω, S.σs ν x * ∫ Ω : S2,
            (h ν).val x Ω * ((h ν).val x Ω - S.Pscat ν x ((h ν).val x) Ω) ∂sphereSurf) +
          2 * ∫ x in S.Ω, S.σs ν x * ∫ Ω : S2,
            (h ν).val x Ω * ((uP ν).val x Ω - S.Pscat ν x ((uP ν).val x) Ω) ∂sphereSurf := by
        rw [← integral_sub (hadm.hint_scat ν) (hsol.primal_adm.hint_scat ν),
          setIntegral_congr_fun S.measurableSet_Ω hsc_pt,
          integral_add hsc_x_int (ml_imul 2 hν_x.2.1), integral_const_mul]
      -- 2c. Absorption term
      have hab_pt : ∀ x ∈ S.Ω,
          S.κ ν x * (∫ Ω : S2, ((ut ν).val x Ω - θt.val x) ^ 2 ∂sphereSurf) -
          S.κ ν x * (∫ Ω : S2, ((uP ν).val x Ω - θ.val x) ^ 2 ∂sphereSurf) =
          S.κ ν x * (∫ Ω : S2, ((h ν).val x Ω - η.val x) ^ 2 ∂sphereSurf) +
          2 * (S.κ ν x * ∫ Ω : S2, (h ν).val x Ω * ((uP ν).val x Ω - θ.val x) ∂sphereSurf) +
          2 * (S.κ ν x * ∫ Ω : S2, η.val x * (θ.val x - (uP ν).val x Ω) ∂sphereSurf) := by
        intro x hx
        have hxi := hint_all.1 ν x hx
        have hsxi := hsol_int.1 ν x hx
        have hut_int : Integrable (fun Ω : S2 => (ut ν).val x Ω) sphereSurf := hxi.2.1
        have huP_int : Integrable (fun Ω : S2 => (uP ν).val x Ω) sphereSurf := hsxi.2.1
        have hut_sq := (hadm.hint_ang ν x).2
        have huP_sq := (hsol.primal_adm.hint_ang ν x).2
        have hut_uP := hxi.2.2.2.1
        have ht_sq : Integrable (fun Ω : S2 => ((ut ν).val x Ω - θt.val x) ^ 2) sphereSurf := by
          have heq : (fun Ω : S2 => ((ut ν).val x Ω - θt.val x) ^ 2) =
              fun Ω : S2 => ((ut ν).val x Ω) ^ 2 - (2 * θt.val x) * (ut ν).val x Ω + (θt.val x) ^ 2 := by
            funext Ω; ring
          rw [heq]; exact (hut_sq.sub (hut_int.const_mul _)).add (integrable_const _)
        have h0_sq : Integrable (fun Ω : S2 => ((uP ν).val x Ω - θ.val x) ^ 2) sphereSurf := by
          have heq : (fun Ω : S2 => ((uP ν).val x Ω - θ.val x) ^ 2) =
              fun Ω : S2 => ((uP ν).val x Ω) ^ 2 - (2 * θ.val x) * (uP ν).val x Ω + (θ.val x) ^ 2 := by
            funext Ω; ring
          rw [heq]; exact (huP_sq.sub (huP_int.const_mul _)).add (integrable_const _)
        have hhη_sq : Integrable (fun Ω : S2 => ((h ν).val x Ω - η.val x) ^ 2) sphereSurf := by
          have heq : (fun Ω : S2 => ((h ν).val x Ω - η.val x) ^ 2) =
              fun Ω : S2 => ((ut ν).val x Ω) ^ 2 - 2 * ((ut ν).val x Ω * (uP ν).val x Ω) +
                ((uP ν).val x Ω) ^ 2 - (2 * η.val x) * (ut ν).val x Ω +
                (2 * η.val x) * (uP ν).val x Ω + (η.val x) ^ 2 := by
            funext Ω; dsimp only [h, WField.sub]; ring
          rw [heq]
          exact (((((hut_sq.sub (hut_uP.const_mul 2)).add huP_sq).sub (hut_int.const_mul _)).add
            (huP_int.const_mul _)).add (integrable_const _))
        have hc1 : Integrable (fun Ω : S2 => (h ν).val x Ω * ((uP ν).val x Ω - θ.val x)) sphereSurf := by
          have heq : (fun Ω : S2 => (h ν).val x Ω * ((uP ν).val x Ω - θ.val x)) =
              fun Ω : S2 => (ut ν).val x Ω * (uP ν).val x Ω - ((uP ν).val x Ω) ^ 2 -
                θ.val x * (ut ν).val x Ω + θ.val x * (uP ν).val x Ω := by
            funext Ω; dsimp only [h, WField.sub]; ring
          rw [heq]
          exact ((hut_uP.sub huP_sq).sub (hut_int.const_mul _)).add (huP_int.const_mul _)
        have hc2 : Integrable (fun Ω : S2 => η.val x * (θ.val x - (uP ν).val x Ω)) sphereSurf := by
          have heq : (fun Ω : S2 => η.val x * (θ.val x - (uP ν).val x Ω)) =
              fun Ω : S2 => (η.val x * θ.val x) - η.val x * (uP ν).val x Ω := by
            funext Ω; ring
          rw [heq]; exact (integrable_const _).sub (huP_int.const_mul _)
        have hlin : (∫ Ω : S2, ((ut ν).val x Ω - θt.val x) ^ 2 ∂sphereSurf) -
            (∫ Ω : S2, ((uP ν).val x Ω - θ.val x) ^ 2 ∂sphereSurf) =
            (∫ Ω : S2, ((h ν).val x Ω - η.val x) ^ 2 ∂sphereSurf) +
            2 * (∫ Ω : S2, (h ν).val x Ω * ((uP ν).val x Ω - θ.val x) ∂sphereSurf) +
            2 * (∫ Ω : S2, η.val x * (θ.val x - (uP ν).val x Ω) ∂sphereSurf) := by
          rw [← integral_sub ht_sq h0_sq, ← integral_const_mul, ← integral_const_mul,
            ← integral_add hhη_sq (ml_imul 2 hc1),
            ← integral_add (ml_iadd hhη_sq (ml_imul 2 hc1)) (ml_imul 2 hc2)]
          congr 1; funext Ω; dsimp only [h, WField.sub, η, H1Field.sub]; ring
        linarith [congrArg (fun z => S.κ ν x * z) hlin]
      have hab_x_int : Integrable (fun x => S.κ ν x * ∫ Ω : S2,
          ((h ν).val x Ω - η.val x) ^ 2 ∂sphereSurf) (volume.restrict S.Ω) := by
        refine (ml_isub (ml_isub (ml_isub (hadm.hint_abs ν) (hsol.primal_adm.hint_abs ν))
          (ml_imul 2 hν_x.2.2.1)) (ml_imul 2 hν_x.2.2.2.1)).congr
          (ae_restrict_of_forall_mem S.measurableSet_Ω ?_)
        intro x hx; dsimp only; linarith [hab_pt x hx]
      have hab_diff : (∫ x in S.Ω, S.κ ν x * ∫ Ω : S2, ((ut ν).val x Ω - θt.val x) ^ 2 ∂sphereSurf) -
          (∫ x in S.Ω, S.κ ν x * ∫ Ω : S2, ((uP ν).val x Ω - θ.val x) ^ 2 ∂sphereSurf) =
          (∫ x in S.Ω, S.κ ν x * ∫ Ω : S2, ((h ν).val x Ω - η.val x) ^ 2 ∂sphereSurf) +
          2 * (∫ x in S.Ω, S.κ ν x * ∫ Ω : S2, (h ν).val x Ω * ((uP ν).val x Ω - θ.val x) ∂sphereSurf) +
          2 * (∫ x in S.Ω, S.κ ν x * ∫ Ω : S2, η.val x * (θ.val x - (uP ν).val x Ω) ∂sphereSurf) := by
        rw [← integral_sub (hadm.hint_abs ν) (hsol.primal_adm.hint_abs ν),
          setIntegral_congr_fun S.measurableSet_Ω hab_pt,
          integral_add (ml_iadd hab_x_int (ml_imul 2 hν_x.2.2.1)) (ml_imul 2 hν_x.2.2.2.1),
          integral_add hab_x_int (ml_imul 2 hν_x.2.2.1),
          integral_const_mul, integral_const_mul]
      -- 2d. Wall term
      have hmeas_D : MeasurableSet S.ΓD := S.measurableSet_ΓH.union S.measurableSet_ΓC
      have hmeas_U : MeasurableSet (S.ΓD ∪ S.Γ0diff) := hmeas_D.union S.measurableSet_Γ0diff
      have hwall_D_pt : ∀ b ∈ S.ΓD,
          2 * Real.pi * (S.εw ν b / (2 - S.εw ν b)) * (lambertAvg (S.normal b) ((ut ν).tr b) - S.θw b) ^ 2 -
          2 * Real.pi * (S.εw ν b / (2 - S.εw ν b)) * (lambertAvg (S.normal b) ((uP ν).tr b) - S.θw b) ^ 2 =
          2 * Real.pi * (S.εw ν b / (2 - S.εw ν b)) * (lambertAvg (S.normal b) ((h ν).tr b)) ^ 2 +
          2 * (2 * Real.pi * (S.εw ν b / (2 - S.εw ν b)) *
            (lambertAvg (S.normal b) ((uP ν).tr b) - S.θw b) *
            lambertAvg (S.normal b) ((h ν).tr b)) := by
        intro b hb
        have havg : lambertAvg (S.normal b) ((h ν).tr b) =
            lambertAvg (S.normal b) ((ut ν).tr b) - lambertAvg (S.normal b) ((uP ν).tr b) :=
          ml_lambertAvg_sub (S.normal b) (hadm.hint_hemi ν b (Or.inl hb)).1
            (hsol.primal_adm.hint_hemi ν b (Or.inl hb)).1
        rw [havg]; ring
      have hwall_D_int : Integrable (fun b => 2 * Real.pi * (S.εw ν b / (2 - S.εw ν b)) *
          (lambertAvg (S.normal b) ((h ν).tr b)) ^ 2) (S.μB.restrict S.ΓD) := by
        refine (ml_isub (ml_isub (hadm.hint_wall ν).1 (hsol.primal_adm.hint_wall ν).1)
          (ml_imul 2 hν_x.2.2.2.2.1)).congr (ae_restrict_of_forall_mem hmeas_D ?_)
        intro b hb; dsimp only; linarith [hwall_D_pt b hb]
      have hwall_fl_pt : ∀ b ∈ S.ΓD ∪ S.Γ0diff,
          2 * (∫ Ω in hemiPlus (S.normal b), inner ℝ (Ω : E3) (S.normal b : E3) *
            (lambertFluct (S.normal b) ((ut ν).tr b) Ω) ^ 2 ∂sphereSurf) -
          2 * (∫ Ω in hemiPlus (S.normal b), inner ℝ (Ω : E3) (S.normal b : E3) *
            (lambertFluct (S.normal b) ((uP ν).tr b) Ω) ^ 2 ∂sphereSurf) =
          2 * (∫ Ω in hemiPlus (S.normal b), inner ℝ (Ω : E3) (S.normal b : E3) *
            (lambertFluct (S.normal b) ((h ν).tr b) Ω) ^ 2 ∂sphereSurf) +
          2 * (2 * ∫ Ω in hemiPlus (S.normal b), inner ℝ (Ω : E3) (S.normal b : E3) *
            lambertFluct (S.normal b) ((uP ν).tr b) Ω *
            lambertFluct (S.normal b) ((h ν).tr b) Ω ∂sphereSurf) := by
        intro b hb
        have hfl_sub : ∀ Ω, lambertFluct (S.normal b) ((h ν).tr b) Ω =
            lambertFluct (S.normal b) ((ut ν).tr b) Ω -
            lambertFluct (S.normal b) ((uP ν).tr b) Ω := fun Ω : S2 =>
          ml_lambertFluct_sub (S.normal b) (hadm.hint_hemi ν b hb).1
            (hsol.primal_adm.hint_hemi ν b hb).1 Ω
        have hprod_tu := ml_integrable_hemi_prod (S.normal b)
          (hadm.hint_hemi ν b hb).1 (hadm.hint_hemi ν b hb).2
          (hsol.primal_adm.hint_hemi ν b hb).1 (hsol.primal_adm.hint_hemi ν b hb).2
        have hdh_sq : Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (S.normal b : E3) *
            (lambertFluct (S.normal b) ((h ν).tr b) Ω) ^ 2)
            (sphereSurf.restrict (hemiPlus (S.normal b))) := by
          have heq : (fun Ω : S2 => inner ℝ (Ω : E3) (S.normal b : E3) *
              (lambertFluct (S.normal b) ((h ν).tr b) Ω) ^ 2) =
              fun Ω : S2 => inner ℝ (Ω : E3) (S.normal b : E3) *
                (lambertFluct (S.normal b) ((ut ν).tr b) Ω) ^ 2 -
              2 * (inner ℝ (Ω : E3) (S.normal b : E3) *
                lambertFluct (S.normal b) ((ut ν).tr b) Ω *
                lambertFluct (S.normal b) ((uP ν).tr b) Ω) +
              inner ℝ (Ω : E3) (S.normal b : E3) *
                (lambertFluct (S.normal b) ((uP ν).tr b) Ω) ^ 2 := by
            funext Ω; rw [hfl_sub Ω]; ring
          rw [heq]
          exact ((hadm.hint_hemi ν b hb).2.sub (hprod_tu.2.const_mul 2)).add
            (hsol.primal_adm.hint_hemi ν b hb).2
        have hdu_dh : Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (S.normal b : E3) *
            lambertFluct (S.normal b) ((uP ν).tr b) Ω *
            lambertFluct (S.normal b) ((h ν).tr b) Ω)
            (sphereSurf.restrict (hemiPlus (S.normal b))) := by
          have heq : (fun Ω : S2 => inner ℝ (Ω : E3) (S.normal b : E3) *
              lambertFluct (S.normal b) ((uP ν).tr b) Ω *
              lambertFluct (S.normal b) ((h ν).tr b) Ω) =
              fun Ω : S2 => inner ℝ (Ω : E3) (S.normal b : E3) *
                lambertFluct (S.normal b) ((ut ν).tr b) Ω *
                lambertFluct (S.normal b) ((uP ν).tr b) Ω -
              inner ℝ (Ω : E3) (S.normal b : E3) *
                (lambertFluct (S.normal b) ((uP ν).tr b) Ω) ^ 2 := by
            funext Ω; rw [hfl_sub Ω]; ring
          rw [heq]; exact hprod_tu.2.sub (hsol.primal_adm.hint_hemi ν b hb).2
        have hlin : (∫ Ω in hemiPlus (S.normal b), inner ℝ (Ω : E3) (S.normal b : E3) *
              (lambertFluct (S.normal b) ((ut ν).tr b) Ω) ^ 2 ∂sphereSurf) -
            (∫ Ω in hemiPlus (S.normal b), inner ℝ (Ω : E3) (S.normal b : E3) *
              (lambertFluct (S.normal b) ((uP ν).tr b) Ω) ^ 2 ∂sphereSurf) =
            (∫ Ω in hemiPlus (S.normal b), inner ℝ (Ω : E3) (S.normal b : E3) *
              (lambertFluct (S.normal b) ((h ν).tr b) Ω) ^ 2 ∂sphereSurf) +
            2 * (∫ Ω in hemiPlus (S.normal b), inner ℝ (Ω : E3) (S.normal b : E3) *
              lambertFluct (S.normal b) ((uP ν).tr b) Ω *
              lambertFluct (S.normal b) ((h ν).tr b) Ω ∂sphereSurf) := by
          rw [← integral_sub (hadm.hint_hemi ν b hb).2 (hsol.primal_adm.hint_hemi ν b hb).2,
            ← integral_const_mul, ← integral_add hdh_sq (ml_imul 2 hdu_dh)]
          congr 1; funext Ω; rw [hfl_sub Ω]; ring
        linarith
      have hwall_fl_int : Integrable (fun b => 2 * ∫ Ω in hemiPlus (S.normal b),
          inner ℝ (Ω : E3) (S.normal b : E3) *
            (lambertFluct (S.normal b) ((h ν).tr b) Ω) ^ 2 ∂sphereSurf)
          (S.μB.restrict (S.ΓD ∪ S.Γ0diff)) := by
        refine (ml_isub (ml_isub (hadm.hint_wall ν).2 (hsol.primal_adm.hint_wall ν).2)
          (ml_imul 2 hν_x.2.2.2.2.2)).congr (ae_restrict_of_forall_mem hmeas_U ?_)
        intro b hb; dsimp only; linarith [hwall_fl_pt b hb]
      -- 2e. Transport Green cancellation of the cross terms
      have hgreen_h := S.transport_green (h ν) (uM ν)
        (S.IsW_sub _ _ (hadm.hu ν) (hsol.primal_adm.hu ν)) (hsol.dual_adm.hu ν)
      have hh_even : ∀ b Ω, (h ν).tr b (negS2 Ω) = (h ν).tr b Ω := fun b Ω => by
        dsimp only [h, WField.sub]; rw [hadm.heven_tr ν b Ω, hsol.primal_adm.heven_tr ν b Ω]
      have hh_spec : ∀ b ∈ S.Γ0spec, ∀ Ω, (h ν).tr b (S.reflDir b Ω) = (h ν).tr b Ω := fun b hb Ω => by
        dsimp only [h, WField.sub]; rw [hadm.hspec ν b hb Ω, hsol.primal_adm.hspec ν b hb Ω]
      have hh_hemi : ∀ b ∈ S.ΓD ∪ S.Γ0diff,
          Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (S.normal b : E3) * (h ν).tr b Ω)
            (sphereSurf.restrict (hemiPlus (S.normal b))) ∧
          Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (S.normal b : E3) *
            (lambertFluct (S.normal b) ((h ν).tr b) Ω) ^ 2)
            (sphereSurf.restrict (hemiPlus (S.normal b))) := by
        intro b hb
        have hfl_sub : ∀ Ω, lambertFluct (S.normal b) ((h ν).tr b) Ω =
            lambertFluct (S.normal b) ((ut ν).tr b) Ω -
            lambertFluct (S.normal b) ((uP ν).tr b) Ω := fun Ω : S2 =>
          ml_lambertFluct_sub (S.normal b) (hadm.hint_hemi ν b hb).1
            (hsol.primal_adm.hint_hemi ν b hb).1 Ω
        have hprod_tu := ml_integrable_hemi_prod (S.normal b)
          (hadm.hint_hemi ν b hb).1 (hadm.hint_hemi ν b hb).2
          (hsol.primal_adm.hint_hemi ν b hb).1 (hsol.primal_adm.hint_hemi ν b hb).2
        refine ⟨?_, ?_⟩
        · have heq : (fun Ω : S2 => inner ℝ (Ω : E3) (S.normal b : E3) * (h ν).tr b Ω) =
              fun Ω : S2 => inner ℝ (Ω : E3) (S.normal b : E3) * (ut ν).tr b Ω -
                inner ℝ (Ω : E3) (S.normal b : E3) * (uP ν).tr b Ω := by
            funext Ω; dsimp only [h, WField.sub]; ring
          rw [heq]; exact (hadm.hint_hemi ν b hb).1.sub (hsol.primal_adm.hint_hemi ν b hb).1
        · have heq : (fun Ω : S2 => inner ℝ (Ω : E3) (S.normal b : E3) *
              (lambertFluct (S.normal b) ((h ν).tr b) Ω) ^ 2) =
              fun Ω : S2 => inner ℝ (Ω : E3) (S.normal b : E3) *
                (lambertFluct (S.normal b) ((ut ν).tr b) Ω) ^ 2 -
              2 * (inner ℝ (Ω : E3) (S.normal b : E3) *
                lambertFluct (S.normal b) ((ut ν).tr b) Ω *
                lambertFluct (S.normal b) ((uP ν).tr b) Ω) +
              inner ℝ (Ω : E3) (S.normal b : E3) *
                (lambertFluct (S.normal b) ((uP ν).tr b) Ω) ^ 2 := by
            funext Ω; rw [hfl_sub Ω]; ring
          rw [heq]
          exact ((hadm.hint_hemi ν b hb).2.sub (hprod_tu.2.const_mul 2)).add
            (hsol.primal_adm.hint_hemi ν b hb).2
      have hgreen_rhs := ml_boundary_even_odd_eval S hsol ν (h ν) hh_even hh_spec hh_hemi
        hν_x.2.2.2.2.1 hν_x.2.2.2.2.2
      have hgreen_lhs_pt : ∀ x ∈ S.Ω,
          (∫ Ω : S2, ((h ν).stream x Ω * (uM ν).val x Ω + (h ν).val x Ω * (uM ν).stream x Ω) ∂sphereSurf) =
          (∫ Ω : S2, (h ν).stream x Ω * (uM ν).val x Ω ∂sphereSurf) -
          (S.σs ν x * ∫ Ω : S2, (h ν).val x Ω * ((uP ν).val x Ω - S.Pscat ν x ((uP ν).val x) Ω) ∂sphereSurf) -
          (S.κ ν x * ∫ Ω : S2, (h ν).val x Ω * ((uP ν).val x Ω - θ.val x) ∂sphereSurf) := by
        intro x hx
        have hxi := hint_all.1 ν x hx
        have hsxi := hsol_int.1 ν x hx
        have h1 := hxi.2.2.2.2.2.2.2
        have hhuP_sc : Integrable (fun Ω : S2 => (h ν).val x Ω *
            ((uP ν).val x Ω - S.Pscat ν x ((uP ν).val x) Ω)) sphereSurf := by
          have heq : (fun Ω : S2 => (h ν).val x Ω * ((uP ν).val x Ω - S.Pscat ν x ((uP ν).val x) Ω)) =
              fun Ω : S2 => (ut ν).val x Ω * (uP ν).val x Ω -
                (ut ν).val x Ω * S.Pscat ν x ((uP ν).val x) Ω -
                (uP ν).val x Ω * ((uP ν).val x Ω - S.Pscat ν x ((uP ν).val x) Ω) := by
            funext Ω; dsimp only [h, WField.sub]; ring
          rw [heq]
          exact (hxi.2.2.2.1.sub hxi.2.2.2.2.2.1).sub (hsol.primal_adm.hint_scat_ang ν x).1
        have hhuP_ab : Integrable (fun Ω : S2 => (h ν).val x Ω * ((uP ν).val x Ω - θ.val x)) sphereSurf := by
          have heq : (fun Ω : S2 => (h ν).val x Ω * ((uP ν).val x Ω - θ.val x)) =
              fun Ω : S2 => (ut ν).val x Ω * (uP ν).val x Ω - ((uP ν).val x Ω) ^ 2 -
                θ.val x * (ut ν).val x Ω + θ.val x * (uP ν).val x Ω := by
            funext Ω; dsimp only [h, WField.sub]; ring
          rw [heq]
          exact ((hxi.2.2.2.1.sub (hsol.primal_adm.hint_ang ν x).2).sub
            (hxi.2.1.const_mul _)).add (hsxi.2.1.const_mul _)
        have hrew : (fun Ω : S2 => (h ν).stream x Ω * (uM ν).val x Ω + (h ν).val x Ω * (uM ν).stream x Ω) =
            fun Ω : S2 => ((h ν).stream x Ω * (uM ν).val x Ω -
              S.σs ν x * ((h ν).val x Ω * ((uP ν).val x Ω - S.Pscat ν x ((uP ν).val x) Ω))) -
              S.κ ν x * ((h ν).val x Ω * ((uP ν).val x Ω - θ.val x)) := by
          funext Ω
          rw [ml_sol_odd_stream S hsol ν hx Ω]
          unfold CoupledLinearSystem.Ccoll
          rw [ml_Pscat_sub_const S ν x ((uP ν).val x) (θ.val x) Ω
            ((hsol.primal_adm.hint_scat_ang ν x).2 Ω)]
          ring
        rw [hrew, integral_sub (ml_isub h1 (ml_imul _ hhuP_sc)) (ml_imul _ hhuP_ab),
          integral_sub h1 (ml_imul _ hhuP_sc), integral_const_mul, integral_const_mul]
      rw [setIntegral_congr_fun S.measurableSet_Ω hgreen_lhs_pt, hgreen_rhs,
        integral_sub (ml_isub hν_x.1 hν_x.2.1) hν_x.2.2.1,
        integral_sub hν_x.1 hν_x.2.1] at hgreen_h
      have hwall_diff : S.Bwall ν (ut ν) - S.Bwall ν (uP ν) =
          (∫ b in S.ΓD, 2 * Real.pi * (S.εw ν b / (2 - S.εw ν b)) *
            (lambertAvg (S.normal b) ((h ν).tr b)) ^ 2 ∂S.μB) +
          (∫ b in S.ΓD ∪ S.Γ0diff, 2 * ∫ Ω in hemiPlus (S.normal b),
            inner ℝ (Ω : E3) (S.normal b : E3) *
              (lambertFluct (S.normal b) ((h ν).tr b) Ω) ^ 2 ∂sphereSurf ∂S.μB) +
          2 * ((∫ b in S.ΓD, 2 * Real.pi * (S.εw ν b / (2 - S.εw ν b)) *
              (lambertAvg (S.normal b) ((uP ν).tr b) - S.θw b) *
              lambertAvg (S.normal b) ((h ν).tr b) ∂S.μB) +
            (∫ b in S.ΓD ∪ S.Γ0diff, 2 * ∫ Ω in hemiPlus (S.normal b),
              inner ℝ (Ω : E3) (S.normal b : E3) *
              lambertFluct (S.normal b) ((uP ν).tr b) Ω *
              lambertFluct (S.normal b) ((h ν).tr b) Ω ∂sphereSurf ∂S.μB)) := by
        unfold CoupledLinearSystem.Bwall
        have hD : (∫ b in S.ΓD, 2 * Real.pi * (S.εw ν b / (2 - S.εw ν b)) *
              (lambertAvg (S.normal b) ((ut ν).tr b) - S.θw b) ^ 2 ∂S.μB) -
            (∫ b in S.ΓD, 2 * Real.pi * (S.εw ν b / (2 - S.εw ν b)) *
              (lambertAvg (S.normal b) ((uP ν).tr b) - S.θw b) ^ 2 ∂S.μB) =
            (∫ b in S.ΓD, 2 * Real.pi * (S.εw ν b / (2 - S.εw ν b)) *
              (lambertAvg (S.normal b) ((h ν).tr b)) ^ 2 ∂S.μB) +
            2 * (∫ b in S.ΓD, 2 * Real.pi * (S.εw ν b / (2 - S.εw ν b)) *
              (lambertAvg (S.normal b) ((uP ν).tr b) - S.θw b) *
              lambertAvg (S.normal b) ((h ν).tr b) ∂S.μB) := by
          rw [← integral_sub (hadm.hint_wall ν).1 (hsol.primal_adm.hint_wall ν).1,
            setIntegral_congr_fun hmeas_D hwall_D_pt,
            integral_add hwall_D_int (ml_imul 2 hν_x.2.2.2.2.1), integral_const_mul]
        have hU : (∫ b in S.ΓD ∪ S.Γ0diff, 2 * ∫ Ω in hemiPlus (S.normal b),
              inner ℝ (Ω : E3) (S.normal b : E3) *
                (lambertFluct (S.normal b) ((ut ν).tr b) Ω) ^ 2 ∂sphereSurf ∂S.μB) -
            (∫ b in S.ΓD ∪ S.Γ0diff, 2 * ∫ Ω in hemiPlus (S.normal b),
              inner ℝ (Ω : E3) (S.normal b : E3) *
                (lambertFluct (S.normal b) ((uP ν).tr b) Ω) ^ 2 ∂sphereSurf ∂S.μB) =
            (∫ b in S.ΓD ∪ S.Γ0diff, 2 * ∫ Ω in hemiPlus (S.normal b),
              inner ℝ (Ω : E3) (S.normal b : E3) *
                (lambertFluct (S.normal b) ((h ν).tr b) Ω) ^ 2 ∂sphereSurf ∂S.μB) +
            2 * (∫ b in S.ΓD ∪ S.Γ0diff, 2 * ∫ Ω in hemiPlus (S.normal b),
              inner ℝ (Ω : E3) (S.normal b : E3) *
              lambertFluct (S.normal b) ((uP ν).tr b) Ω *
              lambertFluct (S.normal b) ((h ν).tr b) Ω ∂sphereSurf ∂S.μB) := by
          rw [← integral_sub (hadm.hint_wall ν).2 (hsol.primal_adm.hint_wall ν).2,
            setIntegral_congr_fun hmeas_U hwall_fl_pt,
            integral_add hwall_fl_int (ml_imul 2 hν_x.2.2.2.2.2)]
          congr 1
          exact integral_const_mul 2 _
        linarith
      refine ⟨?_, hw_x_int, hw_sq_ang, hsc_x_int, hab_x_int, hwall_D_int, hwall_fl_int⟩
      unfold CoupledLinearSystem.EradFreq
      dsimp only [EradHom]
      linarith [hv_diff, hsc_diff, hab_diff, hwall_diff, hgreen_h]
    -- 3. Combine over frequency and cancel with hsol.energy_weak η hη
    have hEradHom_int : Integrable (fun ν => S.w ν * EradHom ν) S.μF := by
      refine (ml_isub (ml_isub hadm.hint_freq hsol.primal_adm.hint_freq)
        (ml_imul 2 hint_all.2.2)).congr (ae_of_all _ fun ν => ?_)
      dsimp only
      have h1 := (hfreq_step ν).1
      linarith [congrArg (fun z => S.w ν * z) h1]
    have henergy : (∫ x in S.Ω, matBilin (S.kc x) (η.grad x) (θ.grad x)) +
        ∫ ν, (S.w ν * ∫ x in S.Ω, S.κ ν x *
          ∫ Ω : S2, η.val x * (θ.val x - (uP ν).val x Ω) ∂sphereSurf) ∂S.μF = 0 := by
      have hw := hsol.energy_weak η hη
      have hrew : (∫ ν, (S.w ν * ∫ x in S.Ω, S.κ ν x *
            ∫ Ω : S2, η.val x * (θ.val x - (u ν).val x Ω) ∂sphereSurf) ∂S.μF) =
          ∫ ν, (S.w ν * ∫ x in S.Ω, S.κ ν x *
            ∫ Ω : S2, η.val x * (θ.val x - (uP ν).val x Ω) ∂sphereSurf) ∂S.μF := by
        congr 1; funext ν; congr 1
        apply setIntegral_congr_fun S.measurableSet_Ω
        intro x hx
        dsimp only
        congr 1
        have huP_i := (hsol_int.1 ν x hx).2.1
        have huM_i := (hsol_int.1 ν x hx).2.2.1
        have h1 : Integrable (fun Ω : S2 => η.val x * (θ.val x - (uP ν).val x Ω)) sphereSurf := by
          have heq : (fun Ω : S2 => η.val x * (θ.val x - (uP ν).val x Ω)) =
              fun Ω : S2 => (η.val x * θ.val x) - η.val x * (uP ν).val x Ω := by funext Ω; ring
          rw [heq]; exact (integrable_const _).sub (huP_i.const_mul _)
        have h2 : Integrable (fun Ω : S2 => η.val x * (uM ν).val x Ω) sphereSurf := huM_i.const_mul _
        have hsplit : (fun Ω : S2 => η.val x * (θ.val x - (u ν).val x Ω)) =
            fun Ω : S2 => η.val x * (θ.val x - (uP ν).val x Ω) - η.val x * (uM ν).val x Ω := by
          funext Ω; dsimp only [uP, uM, WField.evenPart, WField.oddPart, evenAng, oddAng]; ring
        have hodd0 : (∫ Ω : S2, η.val x * (uM ν).val x Ω ∂sphereSurf) = 0 :=
          integral_sphere_odd_zero (fun Ω : S2 => by rw [hsol.dual_adm.hodd ν x Ω]; ring)
        rw [hsplit, integral_sub h1 h2, hodd0, sub_zero]
      linarith
    refine ⟨?_, hEradHom_int, fun ν => (hfreq_step ν).2⟩
    unfold CoupledLinearSystem.JP CoupledLinearSystem.EradCoup
    have hfreq_tot : (∫ ν, S.w ν * S.EradFreq θt (ut ν) (vt ν) ν ∂S.μF) -
        (∫ ν, S.w ν * S.EradFreq θ (uP ν) (vSol ν) ν ∂S.μF) =
        (∫ ν, S.w ν * EradHom ν ∂S.μF) +
        2 * ∫ ν, (S.w ν * ∫ x in S.Ω, S.κ ν x *
          ∫ Ω : S2, η.val x * (θ.val x - (uP ν).val x Ω) ∂sphereSurf) ∂S.μF := by
      rw [← integral_sub hadm.hint_freq hsol.primal_adm.hint_freq,
        ← integral_const_mul, ← integral_add hEradHom_int (ml_imul 2 hint_all.2.2)]
      congr 1; funext ν
      have h1 := (hfreq_step ν).1
      linarith [congrArg (fun z => S.w ν * z) h1]
    linarith
  -- Nonnegativity of each piece of EradHom
  have hEradHom_nonneg : ∀ (θt : H1Field Bdry) (ut : Freq → WField Bdry) (vt : Freq → E3 → S2 → ℝ)
      (_hadm : S.PrimalAdmissible θt ut vt) (ν : Freq),
      let η := H1Field.sub θt θ
      let h := fun ν => WField.sub (ut ν) (uP ν)
      let w := fun ν x Ω => vt ν x Ω - vSol ν x Ω
      0 ≤ (∫ x in S.Ω, ∫ Ω : S2, (w ν x Ω) ^ 2 ∂sphereSurf) ∧
      0 ≤ (∫ x in S.Ω, S.σs ν x * ∫ Ω : S2,
        (h ν).val x Ω * ((h ν).val x Ω - S.Pscat ν x ((h ν).val x) Ω) ∂sphereSurf) ∧
      0 ≤ (∫ x in S.Ω, S.κ ν x * ∫ Ω : S2, ((h ν).val x Ω - η.val x) ^ 2 ∂sphereSurf) ∧
      0 ≤ (∫ b in S.ΓD, 2 * Real.pi * (S.εw ν b / (2 - S.εw ν b)) *
        (lambertAvg (S.normal b) ((h ν).tr b)) ^ 2 ∂S.μB) ∧
      0 ≤ (∫ b in S.ΓD ∪ S.Γ0diff, 2 * ∫ Ω in hemiPlus (S.normal b),
        inner ℝ (Ω : E3) (S.normal b : E3) *
          (lambertFluct (S.normal b) ((h ν).tr b) Ω) ^ 2 ∂sphereSurf ∂S.μB) := by
    intro θt ut vt hadm ν η h w
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact setIntegral_nonneg S.measurableSet_Ω fun x _ =>
        integral_nonneg fun Ω : S2 => sq_nonneg _
    · exact setIntegral_nonneg S.measurableSet_Ω fun x _ =>
        mul_nonneg (S.σs_nonneg ν x)
          (S.I_sub_Pscat_nonneg ν x ((h ν).val x) (isL2S2_sub (hadm.hL2_u ν x) (hsol.primal_adm.hL2_u ν x)))
    · exact setIntegral_nonneg S.measurableSet_Ω fun x _ =>
        mul_nonneg (S.κ_nonneg ν x) (integral_nonneg fun Ω : S2 => sq_nonneg _)
    · exact setIntegral_nonneg (S.measurableSet_ΓH.union S.measurableSet_ΓC) fun b _ => by
        have hε := S.εw_mem ν b
        have h2ε : 0 < 2 - S.εw ν b := by linarith [hε.2]
        have hfrac : 0 ≤ S.εw ν b / (2 - S.εw ν b) := div_nonneg hε.1 h2ε.le
        have hpi := Real.pi_pos.le
        positivity
    · exact setIntegral_nonneg ((S.measurableSet_ΓH.union S.measurableSet_ΓC).union S.measurableSet_Γ0diff) fun b _ =>
        mul_nonneg (by norm_num) (setIntegral_nonneg (ml_hemi_meas (S.normal b)) fun Ω hΩ =>
          mul_nonneg (le_of_lt hΩ) (sq_nonneg _))
  have hEcond_nonneg : ∀ η : H1Field Bdry, 0 ≤ S.Econd η := fun η =>
    setIntegral_nonneg S.measurableSet_Ω fun x _ => by
      have hk := (S.kc_elliptic x (η.grad x)).1
      nlinarith [S.kmin_pos, sq_nonneg ‖η.grad x‖]
  refine ⟨hGeq, ?_, ?_⟩
  · -- Part 2: Gcoupled θ u ≤ JP θt ut vt
    intro θt ut vt hadm
    obtain ⟨hid, _, _⟩ := hdiff_id θt ut vt hadm
    rw [hGeq]
    have hc := hEcond_nonneg (H1Field.sub θt θ)
    have hr : 0 ≤ ∫ ν, S.w ν * (
        (∫ x in S.Ω, ∫ Ω : S2, (vt ν x Ω - vSol ν x Ω) ^ 2 ∂sphereSurf) +
        (∫ x in S.Ω, S.σs ν x * ∫ Ω : S2,
          (WField.sub (ut ν) (uP ν)).val x Ω *
            ((WField.sub (ut ν) (uP ν)).val x Ω - S.Pscat ν x ((WField.sub (ut ν) (uP ν)).val x) Ω) ∂sphereSurf) +
        (∫ x in S.Ω, S.κ ν x * ∫ Ω : S2,
          ((WField.sub (ut ν) (uP ν)).val x Ω - (H1Field.sub θt θ).val x) ^ 2 ∂sphereSurf) +
        (∫ b in S.ΓD, 2 * Real.pi * (S.εw ν b / (2 - S.εw ν b)) *
          (lambertAvg (S.normal b) ((WField.sub (ut ν) (uP ν)).tr b)) ^ 2 ∂S.μB) +
        (∫ b in S.ΓD ∪ S.Γ0diff, 2 * ∫ Ω in hemiPlus (S.normal b),
          inner ℝ (Ω : E3) (S.normal b : E3) *
            (lambertFluct (S.normal b) ((WField.sub (ut ν) (uP ν)).tr b) Ω) ^ 2 ∂sphereSurf ∂S.μB)) ∂S.μF :=
      integral_nonneg fun ν => by
        obtain ⟨h1, h2, h3, h4, h5⟩ := hEradHom_nonneg θt ut vt hadm ν
        exact mul_nonneg (S.w_pos ν).le (by linarith)
    linarith [hid, hc, hr]
  · -- Part 3: Uniqueness when JP θt ut vt = Gcoupled θ u
    intro θt ut vt hadm heq_min
    obtain ⟨hid, hErad_int, hpiece_int⟩ := hdiff_id θt ut vt hadm
    let η := H1Field.sub θt θ
    let h := fun ν => WField.sub (ut ν) (uP ν)
    let w := fun ν x Ω => vt ν x Ω - vSol ν x Ω
    have hc_nn := hEcond_nonneg η
    let EradHom : Freq → ℝ := fun ν =>
      (∫ x in S.Ω, ∫ Ω : S2, (w ν x Ω) ^ 2 ∂sphereSurf) +
      (∫ x in S.Ω, S.σs ν x * ∫ Ω : S2,
        (h ν).val x Ω * ((h ν).val x Ω - S.Pscat ν x ((h ν).val x) Ω) ∂sphereSurf) +
      (∫ x in S.Ω, S.κ ν x * ∫ Ω : S2, ((h ν).val x Ω - η.val x) ^ 2 ∂sphereSurf) +
      (∫ b in S.ΓD, 2 * Real.pi * (S.εw ν b / (2 - S.εw ν b)) *
        (lambertAvg (S.normal b) ((h ν).tr b)) ^ 2 ∂S.μB) +
      (∫ b in S.ΓD ∪ S.Γ0diff, 2 * ∫ Ω in hemiPlus (S.normal b),
        inner ℝ (Ω : E3) (S.normal b : E3) *
          (lambertFluct (S.normal b) ((h ν).tr b) Ω) ^ 2 ∂sphereSurf ∂S.μB)
    have hr_nn : 0 ≤ ∫ ν, S.w ν * EradHom ν ∂S.μF := integral_nonneg fun ν => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hEradHom_nonneg θt ut vt hadm ν
      exact mul_nonneg (S.w_pos ν).le (by linarith)
    have hzero_tot : S.Econd η + ∫ ν, S.w ν * EradHom ν ∂S.μF = 0 := by
      linarith [hid, heq_min, hGeq]
    have hc_zero : S.Econd η = 0 := by linarith
    have hr_zero : (∫ ν, S.w ν * EradHom ν ∂S.μF) = 0 := by linarith
    -- 3a. ∇θt = ∇θ a.e.
    have hgrad_ae : ∀ᵐ x ∂(volume.restrict S.Ω), θt.grad x = θ.grad x := by
      have hη := S.H1bc_sub θt θ hadm.hθ hsol.hθ
      have hnn : 0 ≤ᵐ[volume.restrict S.Ω] fun x => matQuad (S.kc x) (η.grad x) :=
        ae_of_all _ fun x => by
          dsimp only [Pi.zero_apply]
          have hk := (S.kc_elliptic x (η.grad x)).1
          nlinarith [S.kmin_pos, sq_nonneg ‖η.grad x‖]
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn (S.H10_int η hη)).mp hc_zero
      filter_upwards [hae0] with x hx
      dsimp only [Pi.zero_apply] at hx
      have hk := (S.kc_elliptic x (η.grad x)).1
      have hnorm0 : ‖η.grad x‖ = 0 := by
        have hsq : ‖η.grad x‖ ^ 2 ≤ 0 := by nlinarith [S.kmin_pos, hx]
        have : ‖η.grad x‖ ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
        exact sq_eq_zero_iff.mp this
      have hη0 : η.grad x = 0 := norm_eq_zero.mp hnorm0
      exact sub_eq_zero.mp hη0
    -- 3b. EradHom ν = 0 for a.e. ν
    have hErad_ae : ∀ᵐ ν ∂S.μF,
        (∫ x in S.Ω, ∫ Ω : S2, (w ν x Ω) ^ 2 ∂sphereSurf) = 0 ∧
        (∫ x in S.Ω, S.σs ν x * ∫ Ω : S2,
          (h ν).val x Ω * ((h ν).val x Ω - S.Pscat ν x ((h ν).val x) Ω) ∂sphereSurf) = 0 ∧
        (∫ b in S.ΓD, 2 * Real.pi * (S.εw ν b / (2 - S.εw ν b)) *
          (lambertAvg (S.normal b) ((h ν).tr b)) ^ 2 ∂S.μB) = 0 ∧
        (∫ b in S.ΓD ∪ S.Γ0diff, 2 * ∫ Ω in hemiPlus (S.normal b),
          inner ℝ (Ω : E3) (S.normal b : E3) *
            (lambertFluct (S.normal b) ((h ν).tr b) Ω) ^ 2 ∂sphereSurf ∂S.μB) = 0 := by
      have hnn : 0 ≤ᵐ[S.μF] fun ν => S.w ν * (
          (∫ x in S.Ω, ∫ Ω : S2, (w ν x Ω) ^ 2 ∂sphereSurf) +
          (∫ x in S.Ω, S.σs ν x * ∫ Ω : S2,
            (h ν).val x Ω * ((h ν).val x Ω - S.Pscat ν x ((h ν).val x) Ω) ∂sphereSurf) +
          (∫ x in S.Ω, S.κ ν x * ∫ Ω : S2, ((h ν).val x Ω - η.val x) ^ 2 ∂sphereSurf) +
          (∫ b in S.ΓD, 2 * Real.pi * (S.εw ν b / (2 - S.εw ν b)) *
            (lambertAvg (S.normal b) ((h ν).tr b)) ^ 2 ∂S.μB) +
          (∫ b in S.ΓD ∪ S.Γ0diff, 2 * ∫ Ω in hemiPlus (S.normal b),
            inner ℝ (Ω : E3) (S.normal b : E3) *
              (lambertFluct (S.normal b) ((h ν).tr b) Ω) ^ 2 ∂sphereSurf ∂S.μB)) :=
        ae_of_all _ fun ν => by
          obtain ⟨h1, h2, h3, h4, h5⟩ := hEradHom_nonneg θt ut vt hadm ν
          exact mul_nonneg (S.w_pos ν).le (by linarith)
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hErad_int).mp hr_zero
      filter_upwards [hae0] with ν hν
      dsimp only [Pi.zero_apply] at hν
      obtain ⟨h1, h2, h3, h4, h5⟩ := hEradHom_nonneg θt ut vt hadm ν
      have hsum0 := (mul_eq_zero.mp hν).resolve_left (ne_of_gt (S.w_pos ν))
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    refine ⟨hgrad_ae, ?_, ?_⟩
    · -- vt = vSol a.e.
      filter_upwards [hErad_ae] with ν hν
      obtain ⟨hw_int, hw_ang, _, _, _, _⟩ := hpiece_int ν
      have hnn : 0 ≤ᵐ[volume.restrict S.Ω] fun x => ∫ Ω : S2, (w ν x Ω) ^ 2 ∂sphereSurf :=
        ae_of_all _ fun x => integral_nonneg fun Ω : S2 => sq_nonneg _
      have hx0 := (integral_eq_zero_iff_of_nonneg_ae hnn hw_int).mp hν.1
      filter_upwards [hx0, ae_restrict_mem S.measurableSet_Ω] with x hx hxΩ
      have hΩ0 := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun Ω : S2 => sq_nonneg _)
        (hw_ang x hxΩ)).mp hx
      filter_upwards [hΩ0] with Ω hΩ
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hΩ)
    · -- S.InNullspace h
      unfold CoupledLinearSystem.InNullspace
      filter_upwards [hErad_ae] with ν hν
      obtain ⟨hw_int, hw_ang, hsc_int, _, hD_int, hU_int⟩ := hpiece_int ν
      refine ⟨?_, ?_, ?_, ?_⟩
      · -- (h ν).stream x Ω = 0 for a.e. x and all Ω
        have hnn : 0 ≤ᵐ[volume.restrict S.Ω] fun x => ∫ Ω : S2, (w ν x Ω) ^ 2 ∂sphereSurf :=
          ae_of_all _ fun x => integral_nonneg fun Ω : S2 => sq_nonneg _
        have hx0 := (integral_eq_zero_iff_of_nonneg_ae hnn hw_int).mp hν.1
        filter_upwards [hx0, ae_restrict_mem S.measurableSet_Ω] with x hx hxΩ
        have hΩ0 := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun Ω : S2 => sq_nonneg _)
          (hw_ang x hxΩ)).mp hx
        have hwae : ∀ᵐ Ω ∂sphereSurf, w ν x Ω = 0 := by
          filter_upwards [hΩ0] with Ω hΩ; exact sq_eq_zero_iff.mp hΩ
        have hwL2 : IsL2S2 (w ν x) := isL2S2_sub (hadm.hL2_v ν x) (hsol.primal_adm.hL2_v ν x)
        have hCw : ∀ Ω, S.CsqrtM ν x (w ν x) Ω = (h ν).stream x Ω := by
          intro Ω
          dsimp only [w, h, WField.sub]
          rw [S.CsqrtM_sub ν x _ _ (hadm.hL2_v ν x) (hsol.primal_adm.hL2_v ν x),
            hadm.hsqrt ν x hxΩ Ω, hsol.primal_adm.hsqrt ν x hxΩ Ω]
        filter_upwards [S.CsqrtM_ae_zero ν x (w ν x) hwL2 hwae] with Ω hΩ
        rw [← hCw Ω]; exact hΩ
      · -- σs * ∫ h (h - P h) = 0 a.e.
        have hnn : 0 ≤ᵐ[volume.restrict S.Ω] fun x =>
            S.σs ν x * ∫ Ω : S2, (h ν).val x Ω * ((h ν).val x Ω - S.Pscat ν x ((h ν).val x) Ω) ∂sphereSurf :=
          ae_of_all _ fun x => mul_nonneg (S.σs_nonneg ν x)
            (S.I_sub_Pscat_nonneg ν x ((h ν).val x) (isL2S2_sub (hadm.hL2_u ν x) (hsol.primal_adm.hL2_u ν x)))
        exact (integral_eq_zero_iff_of_nonneg_ae hnn hsc_int).mp hν.2.1
      · -- εw * h̄ = 0 a.e. on ΓD
        have hnn : 0 ≤ᵐ[S.μB.restrict S.ΓD] fun b =>
            2 * Real.pi * (S.εw ν b / (2 - S.εw ν b)) *
              (lambertAvg (S.normal b) ((h ν).tr b)) ^ 2 :=
          ae_of_all _ fun b => by
            have hε := S.εw_mem ν b
            have h2ε : 0 < 2 - S.εw ν b := by linarith [hε.2]
            have hfrac : 0 ≤ S.εw ν b / (2 - S.εw ν b) := div_nonneg hε.1 h2ε.le
            have hpi := Real.pi_pos.le
            positivity
        have hb0 := (integral_eq_zero_iff_of_nonneg_ae hnn hD_int).mp hν.2.2.1
        filter_upwards [hb0] with b hb
        have hε := S.εw_mem ν b
        have h2ε : 0 < 2 - S.εw ν b := by linarith [hε.2]
        by_cases hε0 : S.εw ν b = 0
        · rw [hε0, zero_mul]
        · have hpos : 0 < 2 * Real.pi * (S.εw ν b / (2 - S.εw ν b)) := by
            have hεp : 0 < S.εw ν b := lt_of_le_of_ne hε.1 (Ne.symm hε0)
            have hpi := Real.pi_pos
            positivity
          have hsq0 : (lambertAvg (S.normal b) ((h ν).tr b)) ^ 2 = 0 :=
            (mul_eq_zero.mp hb).resolve_left (ne_of_gt hpos)
          rw [sq_eq_zero_iff.mp hsq0, mul_zero]
      · -- ∫_{hemiPlus} (Ω·n) (δh)^2 = 0 a.e. on ΓD ∪ Γ0diff
        have hnn : 0 ≤ᵐ[S.μB.restrict (S.ΓD ∪ S.Γ0diff)] fun b =>
            2 * ∫ Ω in hemiPlus (S.normal b), inner ℝ (Ω : E3) (S.normal b : E3) *
              (lambertFluct (S.normal b) ((h ν).tr b) Ω) ^ 2 ∂sphereSurf :=
          ae_of_all _ fun b => mul_nonneg (by norm_num)
            (setIntegral_nonneg (ml_hemi_meas (S.normal b)) fun Ω hΩ =>
              mul_nonneg (le_of_lt hΩ) (sq_nonneg _))
        have hb0 := (integral_eq_zero_iff_of_nonneg_ae hnn hU_int).mp hν.2.2.2
        filter_upwards [hb0] with b hb
        dsimp only [Pi.zero_apply] at hb
        linarith

/-! ## Master Lemma 0(2): Dual Maximum Principle -/

/-- **Master Lemma 0(2) (`lem:master`, eq. `eq:dual_mult`): Dual maximum principle.**
For any weak solution `(θ, u)` of a `CoupledLinearSystem` and every dual-admissible flux tuple
`(q_c, ũ⁻, r̃) ∈ A_D`, we have `D[q_c, ũ⁻, r̃] · G_coupled ≥ (Q[q_c, ũ⁻])²`, hence
`G_coupled ≥ Q² / D` whenever `D > 0`, with equality attained at the physical dual tuple
`(-k_c ∇θ, u⁻, C_+^{1/2}(u⁺ - θ))`. -/
theorem master_lemma_dual {Freq Bdry : Type*} [MeasurableSpace Freq] [MeasurableSpace Bdry]
    (S : CoupledLinearSystem Freq Bdry)
    (θ : H1Field Bdry) (u : Freq → WField Bdry) (hsol : S.WeakSolution θ u)
    (θbc : H1Field Bdry) (hθbc : S.IsH1bc θbc)
    (hdual_int : ∀ (qc : E3 → E3) (ut : Freq → WField Bdry) (r : Freq → E3 → S2 → ℝ),
      S.DualAdmissible qc ut r →
      let uP := fun ν => (u ν).evenPart
      let uM := fun ν => (u ν).oddPart
      let rSol := fun ν x Ω => S.CsqrtP ν x (fun ω => (uP ν).val x ω - θ.val x) Ω
      (∀ ν, ∀ x ∈ S.Ω,
        Integrable (fun Ω : S2 => S.CsqrtM ν x ((uM ν).val x) Ω * S.CsqrtM ν x ((ut ν).val x) Ω) sphereSurf ∧
        Integrable (fun Ω : S2 => r ν x Ω * rSol ν x Ω) sphereSurf ∧
        Integrable (fun Ω : S2 => (uP ν).stream x Ω * (ut ν).val x Ω) sphereSurf ∧
        Integrable (fun Ω : S2 => ((uP ν).val x Ω - θ.val x) * (ut ν).stream x Ω) sphereSurf) ∧
      (∀ ν,
        Integrable (fun x => ∫ Ω : S2,
          S.CsqrtM ν x ((uM ν).val x) Ω * S.CsqrtM ν x ((ut ν).val x) Ω ∂sphereSurf)
          (volume.restrict S.Ω) ∧
        Integrable (fun x => ∫ Ω : S2, r ν x Ω * rSol ν x Ω ∂sphereSurf)
          (volume.restrict S.Ω) ∧
        Integrable (fun b => 2 * Real.pi * ((2 - S.εw ν b) / S.εw ν b) *
          lambertAvg (S.normal b) ((uM ν).tr b) * lambertAvg (S.normal b) ((ut ν).tr b))
          (S.μB.restrict (S.ΓD ∩ {b | 0 < S.εw ν b})) ∧
        Integrable (fun b => 2 * ∫ Ω in hemiPlus (S.normal b),
          inner ℝ (Ω : E3) (S.normal b : E3) *
          lambertFluct (S.normal b) ((uM ν).tr b) Ω *
          lambertFluct (S.normal b) ((ut ν).tr b) Ω ∂sphereSurf)
          (S.μB.restrict (S.ΓD ∪ S.Γ0diff)))) :
    let qcSol : E3 → E3 := fun x => -matApply (S.kc x) (θ.grad x)
    let uOdd : Freq → WField Bdry := fun ν => (u ν).oddPart
    let rSol : Freq → E3 → S2 → ℝ :=
      fun ν x Ω => S.CsqrtP ν x (fun ω => (u ν).evenPart.val x ω - θ.val x) Ω
    (∀ qc ut r, S.DualAdmissible qc ut r →
      (S.Qflux θbc qc ut) ^ 2 ≤ S.Ddual qc ut r * S.Gcoupled θ u ∧
      (0 < S.Ddual qc ut r → (S.Qflux θbc qc ut) ^ 2 / S.Ddual qc ut r ≤ S.Gcoupled θ u)) ∧
    S.Qflux θbc qcSol uOdd = S.Gcoupled θ u ∧
    S.Ddual qcSol uOdd rSol = S.Gcoupled θ u := by
  intro qcSol uOdd rSol
  let uP : Freq → WField Bdry := fun ν => (u ν).evenPart
  -- Step 1: Qflux θbc qc ut = Qflux θ qc ut for any DualAdmissible qc ut r
  have hQ_indep : ∀ qc ut r, S.DualAdmissible qc ut r → S.Qflux θbc qc ut = S.Qflux θ qc ut := by
    intro qc ut r hadm
    let φ := H1Field.sub θbc θ
    have hφ : S.IsH10 φ := S.H1bc_sub θbc θ hθbc hsol.hθ
    have hdiv0 := hadm.hdiv φ hφ
    have h1 := hadm.hint_Qflux θbc hθbc
    have h2 := hadm.hint_Qflux θ hsol.hθ
    have hcond : (∫ x in S.Ω, -inner ℝ (φ.grad x) (qc x)) =
        (∫ x in S.Ω, -inner ℝ (θbc.grad x) (qc x)) - ∫ x in S.Ω, -inner ℝ (θ.grad x) (qc x) := by
      rw [← integral_sub h1.1 h2.1]
      congr 1; funext x
      change -inner ℝ (θbc.grad x - θ.grad x) (qc x) = _
      rw [inner_sub_left]; ring
    have hrad_x : ∀ ν,
        (∫ x in S.Ω, ∫ Ω : S2, (-inner ℝ (Ω : E3) (φ.grad x)) * (ut ν).val x Ω ∂sphereSurf) =
        (∫ x in S.Ω, ∫ Ω : S2, (-inner ℝ (Ω : E3) (θbc.grad x)) * (ut ν).val x Ω ∂sphereSurf) -
        (∫ x in S.Ω, ∫ Ω : S2, (-inner ℝ (Ω : E3) (θ.grad x)) * (ut ν).val x Ω ∂sphereSurf) := by
      intro ν
      rw [← integral_sub (h1.2.2 ν).1 (h2.2.2 ν).1]
      congr 1; funext x
      rw [← integral_sub ((h1.2.2 ν).2 x) ((h2.2.2 ν).2 x)]
      congr 1; funext Ω
      change (-inner ℝ (Ω : E3) (θbc.grad x - θ.grad x)) * (ut ν).val x Ω = _
      rw [inner_sub_right]; ring
    have hrad : (∫ ν, (S.w ν * ∫ x in S.Ω, ∫ Ω : S2, (-inner ℝ (Ω : E3) (φ.grad x)) * (ut ν).val x Ω ∂sphereSurf) ∂S.μF) =
        (∫ ν, (S.w ν * ∫ x in S.Ω, ∫ Ω : S2, (-inner ℝ (Ω : E3) (θbc.grad x)) * (ut ν).val x Ω ∂sphereSurf) ∂S.μF) -
        (∫ ν, (S.w ν * ∫ x in S.Ω, ∫ Ω : S2, (-inner ℝ (Ω : E3) (θ.grad x)) * (ut ν).val x Ω ∂sphereSurf) ∂S.μF) := by
      rw [← integral_sub h1.2.1 h2.2.1]
      congr 1; funext ν
      rw [hrad_x ν]; ring
    unfold CoupledLinearSystem.Qflux at hdiv0 ⊢
    linarith
  -- Step 2: Bilinear dual identity for Qflux θ qc ut via transport_green (uP - θ) ut
  have hQ_bilin_freq : ∀ qc ut r (hadm : S.DualAdmissible qc ut r) (ν : Freq),
      (∫ x in S.Ω, ∫ Ω : S2, (-inner ℝ (Ω : E3) (θ.grad x)) * (ut ν).val x Ω ∂sphereSurf) =
      (∫ x in S.Ω, ∫ Ω : S2, S.CsqrtM ν x ((uOdd ν).val x) Ω * S.CsqrtM ν x ((ut ν).val x) Ω ∂sphereSurf) +
      (∫ x in S.Ω, ∫ Ω : S2, r ν x Ω * rSol ν x Ω ∂sphereSurf) +
      (∫ b in S.ΓD ∩ {b | 0 < S.εw ν b}, 2 * Real.pi * ((2 - S.εw ν b) / S.εw ν b) *
        lambertAvg (S.normal b) ((uOdd ν).tr b) * lambertAvg (S.normal b) ((ut ν).tr b) ∂S.μB) +
      (∫ b in S.ΓD ∪ S.Γ0diff, 2 * ∫ Ω in hemiPlus (S.normal b),
        inner ℝ (Ω : E3) (S.normal b : E3) *
        lambertFluct (S.normal b) ((uOdd ν).tr b) Ω *
        lambertFluct (S.normal b) ((ut ν).tr b) Ω ∂sphereSurf ∂S.μB) := by
    intro qc ut r hadm ν
    have hdi := hdual_int qc ut r hadm
    let f : WField Bdry := WField.sub (uP ν) θ.toWField
    have hfW : S.IsW f := S.IsW_sub _ _ (hsol.primal_adm.hu ν) (S.IsW_liftH1 θ (Or.inl hsol.hθ))
    have hgreen := S.transport_green f (ut ν) hfW (hadm.hu ν)
    have hrhs := ml_dual_boundary_eval S hsol ν hadm (hdi.2 ν).2.2.1 (hdi.2 ν).2.2.2
    have hbulk_pt : ∀ x ∈ S.Ω,
        (∫ Ω : S2, (f.stream x Ω * (ut ν).val x Ω + f.val x Ω * (ut ν).stream x Ω) ∂sphereSurf) =
        (∫ Ω : S2, (-inner ℝ (Ω : E3) (θ.grad x)) * (ut ν).val x Ω ∂sphereSurf) -
        (∫ Ω : S2, S.CsqrtM ν x ((uOdd ν).val x) Ω * S.CsqrtM ν x ((ut ν).val x) Ω ∂sphereSurf) -
        (∫ Ω : S2, r ν x Ω * rSol ν x Ω ∂sphereSurf) := by
      intro x hx
      have hxi := hdi.1 ν x hx
      have hq_i := ((hadm.hint_Qflux θ hsol.hθ).2.2 ν).2 x
      have hrew : (fun Ω : S2 => f.stream x Ω * (ut ν).val x Ω + f.val x Ω * (ut ν).stream x Ω) =
          fun Ω : S2 => ((-inner ℝ (Ω : E3) (θ.grad x)) * (ut ν).val x Ω +
            (uP ν).stream x Ω * (ut ν).val x Ω) +
            ((uP ν).val x Ω - θ.val x) * (ut ν).stream x Ω := by
        funext Ω; dsimp only [f, WField.sub, H1Field.toWField]; ring
      rw [hrew, integral_add (ml_iadd hq_i hxi.2.2.1) hxi.2.2.2, integral_add hq_i hxi.2.2.1]
      have htermM : (∫ Ω : S2, (uP ν).stream x Ω * (ut ν).val x Ω ∂sphereSurf) =
          -(∫ Ω : S2, S.CsqrtM ν x ((uOdd ν).val x) Ω * S.CsqrtM ν x ((ut ν).val x) Ω ∂sphereSurf) := by
        have hL2Odd := hsol.dual_adm.hL2_u ν x
        have heq1 : (fun Ω : S2 => (uP ν).stream x Ω * (ut ν).val x Ω) =
            fun Ω : S2 => -(S.CsqrtM ν x (S.CsqrtM ν x ((uOdd ν).val x)) Ω * (ut ν).val x Ω) := by
          funext Ω
          rw [ml_sol_even_stream S hsol ν hx Ω,
            S.CsqrtM_sq_apply ν x ((uOdd ν).val x) hL2Odd (hsol.dual_adm.hodd ν x) Ω]
          unfold CoupledLinearSystem.Ccoll CoupledLinearSystem.Pscat
          ring
        rw [heq1, integral_neg,
          S.CsqrtM_symm ν x (S.CsqrtM ν x ((uOdd ν).val x)) ((ut ν).val x)
            (S.CsqrtM_L2 ν x _ hL2Odd) (hadm.hL2_u ν x)]
      have htermP : (∫ Ω : S2, ((uP ν).val x Ω - θ.val x) * (ut ν).stream x Ω ∂sphereSurf) =
          -(∫ Ω : S2, r ν x Ω * rSol ν x Ω ∂sphereSurf) := by
        have heq1 : (fun Ω : S2 => ((uP ν).val x Ω - θ.val x) * (ut ν).stream x Ω) =
            fun Ω : S2 => -(S.CsqrtP ν x (r ν x) Ω * ((uP ν).val x Ω - θ.val x)) := by
          funext Ω
          have hs := hadm.hsqrt ν x hx Ω
          have hs' : (ut ν).stream x Ω = -S.CsqrtP ν x (r ν x) Ω := by linarith
          rw [hs']; ring
        rw [heq1, integral_neg,
          S.CsqrtP_symm ν x (r ν x) (fun ω => (uP ν).val x ω - θ.val x)
            (hadm.hL2_r ν x) (isL2S2_sub (hsol.primal_adm.hL2_u ν x) (isL2S2_const (θ.val x)))]
      rw [htermM, htermP]; ring
    rw [setIntegral_congr_fun S.measurableSet_Ω hbulk_pt] at hgreen
    change _ = ∫ b in S.ΓH ∪ S.ΓC ∪ S.Γ0spec ∪ S.Γ0diff,
      ∫ Ω : S2, inner ℝ (Ω : E3) (S.normal b : E3) *
        ((u ν).evenPart.tr b Ω - θ.tr b) * (ut ν).tr b Ω ∂sphereSurf ∂S.μB at hgreen
    rw [hrhs] at hgreen
    have hq_x := ((hadm.hint_Qflux θ hsol.hθ).2.2 ν).1
    have hM_x := (hdi.2 ν).1
    have hP_x := (hdi.2 ν).2.1
    rw [integral_sub (ml_isub hq_x hM_x) hP_x, integral_sub hq_x hM_x] at hgreen
    linarith
  -- Step 3: Ddual qcSol uOdd rSol = Gcoupled θ u (by setting (qc, ut, r) = (qcSol, uOdd, rSol)!)
  have hD_eq_G : S.Ddual qcSol uOdd rSol = S.Gcoupled θ u := by
    have hcond : (∫ x in S.Ω, matQuad (S.kcInv x) (qcSol x)) =
        ∫ x in S.Ω, -inner ℝ (θ.grad x) (qcSol x) := by
      congr 1; funext x
      exact ml_matBilin_kcInv_qcSol S x (qcSol x) (θ.grad x)
    have hrad : ∀ ν,
        (∫ x in S.Ω, ∫ Ω : S2, (uOdd ν).val x Ω * S.Ccoll ν x ((uOdd ν).val x) Ω ∂sphereSurf) +
        (∫ x in S.Ω, ∫ Ω : S2, (rSol ν x Ω) ^ 2 ∂sphereSurf) +
        S.BwallStar ν (uOdd ν) =
        ∫ x in S.Ω, ∫ Ω : S2, (-inner ℝ (Ω : E3) (θ.grad x)) * (uOdd ν).val x Ω ∂sphereSurf := by
      intro ν
      have hb := hQ_bilin_freq qcSol uOdd rSol hsol.dual_adm ν
      have hM_eq : (∫ x in S.Ω, ∫ Ω : S2, (uOdd ν).val x Ω * S.Ccoll ν x ((uOdd ν).val x) Ω ∂sphereSurf) =
          ∫ x in S.Ω, ∫ Ω : S2, S.CsqrtM ν x ((uOdd ν).val x) Ω * S.CsqrtM ν x ((uOdd ν).val x) Ω ∂sphereSurf := by
        apply setIntegral_congr_fun S.measurableSet_Ω
        intro x _
        dsimp only
        have hL2Odd := hsol.dual_adm.hL2_u ν x
        have h1 : (fun Ω : S2 => (uOdd ν).val x Ω * S.Ccoll ν x ((uOdd ν).val x) Ω) =
            fun Ω : S2 => (uOdd ν).val x Ω * S.CsqrtM ν x (S.CsqrtM ν x ((uOdd ν).val x)) Ω := by
          funext Ω
          rw [S.CsqrtM_sq_apply ν x ((uOdd ν).val x) hL2Odd (hsol.dual_adm.hodd ν x) Ω]
          rfl
        rw [h1, ← S.CsqrtM_symm ν x ((uOdd ν).val x) (S.CsqrtM ν x ((uOdd ν).val x))
          hL2Odd (S.CsqrtM_L2 ν x _ hL2Odd)]
      have hr_eq : (∫ x in S.Ω, ∫ Ω : S2, (rSol ν x Ω) ^ 2 ∂sphereSurf) =
          ∫ x in S.Ω, ∫ Ω : S2, rSol ν x Ω * rSol ν x Ω ∂sphereSurf := by
        congr 1; funext x; congr 1; funext Ω; ring
      have hw_eq : S.BwallStar ν (uOdd ν) =
          (∫ b in S.ΓD ∩ {b | 0 < S.εw ν b}, 2 * Real.pi * ((2 - S.εw ν b) / S.εw ν b) *
            lambertAvg (S.normal b) ((uOdd ν).tr b) * lambertAvg (S.normal b) ((uOdd ν).tr b) ∂S.μB) +
          (∫ b in S.ΓD ∪ S.Γ0diff, 2 * ∫ Ω in hemiPlus (S.normal b),
            inner ℝ (Ω : E3) (S.normal b : E3) *
            lambertFluct (S.normal b) ((uOdd ν).tr b) Ω *
            lambertFluct (S.normal b) ((uOdd ν).tr b) Ω ∂sphereSurf ∂S.μB) := by
        unfold CoupledLinearSystem.BwallStar
        congr 1
        · congr 1; funext b; ring
        · congr 1; funext b; congr 1; congr 1; funext Ω; ring
      rw [hM_eq, hr_eq, hw_eq]
      linarith [hb]
    unfold CoupledLinearSystem.Ddual CoupledLinearSystem.Gcoupled CoupledLinearSystem.Qflux
    rw [hcond]
    congr 1; congr 1; funext ν
    rw [hrad ν]
  -- Step 4: Nonnegativity of P(t) = Ddual - 2 t Qflux + t² Gcoupled for all t ∈ ℝ
  have hpoly_nonneg : ∀ qc ut r (hadm : S.DualAdmissible qc ut r) (t : ℝ),
      0 ≤ S.Ddual qc ut r - 2 * t * S.Qflux θ qc ut + t ^ 2 * S.Gcoupled θ u := by
    intro qc ut r hadm t
    have hdi := hdual_int qc ut r hadm
    rw [← hD_eq_G]
    -- Conduction quadratic ≥ 0
    have hcond_nn : 0 ≤ (∫ x in S.Ω, matQuad (S.kcInv x) (qc x)) -
        2 * t * (∫ x in S.Ω, -inner ℝ (θ.grad x) (qc x)) +
        t ^ 2 * (∫ x in S.Ω, matQuad (S.kcInv x) (qcSol x)) := by
      refine ml_integral_quad_nonneg hadm.hint_cond (hadm.hint_Qflux θ hsol.hθ).1
        hsol.dual_adm.hint_cond (ae_of_all _ fun x => ?_)
      have hq := ml_matQuad_sub_smul (S.kcInv x) (S.kcInv_symm x) t (qc x) (qcSol x)
      have hb : matBilin (S.kcInv x) (qc x) (qcSol x) = -inner ℝ (θ.grad x) (qc x) :=
        ml_matBilin_kcInv_qcSol S x (qc x) (θ.grad x)
      have hnn := ml_matQuad_kcInv_nonneg S x (qc x - t • qcSol x)
      rw [hb] at hq
      linarith
    -- Frequency quadratic ≥ 0
    have hfreq_nn : ∀ ν,
        0 ≤ ((∫ x in S.Ω, ∫ Ω : S2, (ut ν).val x Ω * S.Ccoll ν x ((ut ν).val x) Ω ∂sphereSurf) +
             (∫ x in S.Ω, ∫ Ω : S2, (r ν x Ω) ^ 2 ∂sphereSurf) +
             S.BwallStar ν (ut ν)) -
            2 * t * (∫ x in S.Ω, ∫ Ω : S2, (-inner ℝ (Ω : E3) (θ.grad x)) * (ut ν).val x Ω ∂sphereSurf) +
            t ^ 2 * ((∫ x in S.Ω, ∫ Ω : S2, (uOdd ν).val x Ω * S.Ccoll ν x ((uOdd ν).val x) Ω ∂sphereSurf) +
             (∫ x in S.Ω, ∫ Ω : S2, (rSol ν x Ω) ^ 2 ∂sphereSurf) +
             S.BwallStar ν (uOdd ν)) := by
      intro ν
      rw [hQ_bilin_freq qc ut r hadm ν]
      -- (i) CsqrtM quadratic ≥ 0
      have hM_nn : 0 ≤ (∫ x in S.Ω, ∫ Ω : S2, (ut ν).val x Ω * S.Ccoll ν x ((ut ν).val x) Ω ∂sphereSurf) -
          2 * t * (∫ x in S.Ω, ∫ Ω : S2, S.CsqrtM ν x ((uOdd ν).val x) Ω * S.CsqrtM ν x ((ut ν).val x) Ω ∂sphereSurf) +
          t ^ 2 * (∫ x in S.Ω, ∫ Ω : S2, (uOdd ν).val x Ω * S.Ccoll ν x ((uOdd ν).val x) Ω ∂sphereSurf) := by
        refine ml_integral_quad_nonneg (hadm.hint_coll ν) (hdi.2 ν).1 (hsol.dual_adm.hint_coll ν)
          (ae_restrict_of_forall_mem S.measurableSet_Ω fun x hx => ?_)
        have hM1 : (∫ Ω : S2, (ut ν).val x Ω * S.Ccoll ν x ((ut ν).val x) Ω ∂sphereSurf) =
            ∫ Ω : S2, (S.CsqrtM ν x ((ut ν).val x) Ω) ^ 2 ∂sphereSurf := by
          have hL2t := hadm.hL2_u ν x
          have heq : (fun Ω : S2 => (ut ν).val x Ω * S.Ccoll ν x ((ut ν).val x) Ω) =
              fun Ω : S2 => (ut ν).val x Ω * S.CsqrtM ν x (S.CsqrtM ν x ((ut ν).val x)) Ω := by
            funext Ω; rw [S.CsqrtM_sq_apply ν x ((ut ν).val x) hL2t (hadm.hodd ν x) Ω]; rfl
          rw [heq, ← S.CsqrtM_symm ν x ((ut ν).val x) (S.CsqrtM ν x ((ut ν).val x))
            hL2t (S.CsqrtM_L2 ν x _ hL2t)]
          congr 1; funext Ω; ring
        have hM3 : (∫ Ω : S2, (uOdd ν).val x Ω * S.Ccoll ν x ((uOdd ν).val x) Ω ∂sphereSurf) =
            ∫ Ω : S2, (S.CsqrtM ν x ((uOdd ν).val x) Ω) ^ 2 ∂sphereSurf := by
          have hL2Odd := hsol.dual_adm.hL2_u ν x
          have heq : (fun Ω : S2 => (uOdd ν).val x Ω * S.Ccoll ν x ((uOdd ν).val x) Ω) =
              fun Ω : S2 => (uOdd ν).val x Ω * S.CsqrtM ν x (S.CsqrtM ν x ((uOdd ν).val x)) Ω := by
            funext Ω; rw [S.CsqrtM_sq_apply ν x ((uOdd ν).val x) hL2Odd (hsol.dual_adm.hodd ν x) Ω]; rfl
          rw [heq, ← S.CsqrtM_symm ν x ((uOdd ν).val x) (S.CsqrtM ν x ((uOdd ν).val x))
            hL2Odd (S.CsqrtM_L2 ν x _ hL2Odd)]
          congr 1; funext Ω; ring
        rw [hM1, hM3]
        refine ml_integral_quad_nonneg (hadm.hint_ang ν x).2 (hdi.1 ν x hx).1
          (hsol.dual_adm.hint_ang ν x).2 (ae_of_all _ fun Ω : S2 => ?_)
        nlinarith [sq_nonneg (S.CsqrtM ν x ((ut ν).val x) Ω - t * S.CsqrtM ν x ((uOdd ν).val x) Ω)]
      -- (ii) r quadratic ≥ 0
      have hr_nn : 0 ≤ (∫ x in S.Ω, ∫ Ω : S2, (r ν x Ω) ^ 2 ∂sphereSurf) -
          2 * t * (∫ x in S.Ω, ∫ Ω : S2, r ν x Ω * rSol ν x Ω ∂sphereSurf) +
          t ^ 2 * (∫ x in S.Ω, ∫ Ω : S2, (rSol ν x Ω) ^ 2 ∂sphereSurf) := by
        refine ml_integral_quad_nonneg (hadm.hint_r ν) (hdi.2 ν).2.1 (hsol.dual_adm.hint_r ν)
          (ae_restrict_of_forall_mem S.measurableSet_Ω fun x hx => ?_)
        refine ml_integral_quad_nonneg (hadm.hint_ang ν x).1 (hdi.1 ν x hx).2.1
          (hsol.dual_adm.hint_ang ν x).1 (ae_of_all _ fun Ω : S2 => ?_)
        nlinarith [sq_nonneg (r ν x Ω - t * rSol ν x Ω)]
      -- (iii) BwallStar quadratic ≥ 0
      have hw1_nn : 0 ≤ (∫ b in S.ΓD ∩ {b | 0 < S.εw ν b},
            2 * Real.pi * ((2 - S.εw ν b) / S.εw ν b) * (lambertAvg (S.normal b) ((ut ν).tr b)) ^ 2 ∂S.μB) -
          2 * t * (∫ b in S.ΓD ∩ {b | 0 < S.εw ν b},
            2 * Real.pi * ((2 - S.εw ν b) / S.εw ν b) *
              lambertAvg (S.normal b) ((uOdd ν).tr b) * lambertAvg (S.normal b) ((ut ν).tr b) ∂S.μB) +
          t ^ 2 * (∫ b in S.ΓD ∩ {b | 0 < S.εw ν b},
            2 * Real.pi * ((2 - S.εw ν b) / S.εw ν b) * (lambertAvg (S.normal b) ((uOdd ν).tr b)) ^ 2 ∂S.μB) := by
        have hmeas_pos : MeasurableSet (S.ΓD ∩ {b | 0 < S.εw ν b}) :=
          (S.measurableSet_ΓH.union S.measurableSet_ΓC).inter
            (measurableSet_lt measurable_const (S.εw_meas ν))
        refine ml_integral_quad_nonneg (hadm.hint_wall_star ν).1 (hdi.2 ν).2.2.1
          (hsol.dual_adm.hint_wall_star ν).1 (ae_restrict_of_forall_mem hmeas_pos fun b hb => ?_)
        have hε := S.εw_mem ν b
        have h2ε : 0 < 2 - S.εw ν b := by linarith [hε.2]
        have hεp : 0 < S.εw ν b := hb.2
        have hcoeff : 0 ≤ 2 * Real.pi * ((2 - S.εw ν b) / S.εw ν b) := by
          have hpi := Real.pi_pos.le
          positivity
        nlinarith [mul_nonneg hcoeff
          (sq_nonneg (lambertAvg (S.normal b) ((ut ν).tr b) - t * lambertAvg (S.normal b) ((uOdd ν).tr b)))]
      have hw2_nn : 0 ≤ (∫ b in S.ΓD ∪ S.Γ0diff, 2 * ∫ Ω in hemiPlus (S.normal b),
            inner ℝ (Ω : E3) (S.normal b : E3) * (lambertFluct (S.normal b) ((ut ν).tr b) Ω) ^ 2 ∂sphereSurf ∂S.μB) -
          2 * t * (∫ b in S.ΓD ∪ S.Γ0diff, 2 * ∫ Ω in hemiPlus (S.normal b),
            inner ℝ (Ω : E3) (S.normal b : E3) *
              lambertFluct (S.normal b) ((uOdd ν).tr b) Ω *
              lambertFluct (S.normal b) ((ut ν).tr b) Ω ∂sphereSurf ∂S.μB) +
          t ^ 2 * (∫ b in S.ΓD ∪ S.Γ0diff, 2 * ∫ Ω in hemiPlus (S.normal b),
            inner ℝ (Ω : E3) (S.normal b : E3) * (lambertFluct (S.normal b) ((uOdd ν).tr b) Ω) ^ 2 ∂sphereSurf ∂S.μB) := by
        have hmeas_U : MeasurableSet (S.ΓD ∪ S.Γ0diff) :=
          (S.measurableSet_ΓH.union S.measurableSet_ΓC).union S.measurableSet_Γ0diff
        refine ml_integral_quad_nonneg (hadm.hint_wall_star ν).2 (hdi.2 ν).2.2.2
          (hsol.dual_adm.hint_wall_star ν).2 (ae_restrict_of_forall_mem hmeas_U fun b hb => ?_)
        have hprod := ml_integrable_hemi_prod (S.normal b)
          (hsol.dual_adm.hint_hemi ν b hb).1 (hsol.dual_adm.hint_hemi ν b hb).2
          (hadm.hint_hemi ν b hb).1 (hadm.hint_hemi ν b hb).2
        have hinner := ml_integral_quad_nonneg (hadm.hint_hemi ν b hb).2 hprod.2
          (hsol.dual_adm.hint_hemi ν b hb).2
          (ae_restrict_of_forall_mem (ml_hemi_meas (S.normal b)) fun Ω hΩ => by
            nlinarith [mul_nonneg (le_of_lt hΩ)
              (sq_nonneg (lambertFluct (S.normal b) ((ut ν).tr b) Ω -
                t * lambertFluct (S.normal b) ((uOdd ν).tr b) Ω))])
        linarith
      unfold CoupledLinearSystem.BwallStar
      linarith [hM_nn, hr_nn, hw1_nn, hw2_nn]
    have hfreq_tot : 0 ≤ (∫ ν, S.w ν * (
          (∫ x in S.Ω, ∫ Ω : S2, (ut ν).val x Ω * S.Ccoll ν x ((ut ν).val x) Ω ∂sphereSurf) +
          (∫ x in S.Ω, ∫ Ω : S2, (r ν x Ω) ^ 2 ∂sphereSurf) +
          S.BwallStar ν (ut ν)) ∂S.μF) -
        2 * t * (∫ ν, (S.w ν * ∫ x in S.Ω, ∫ Ω : S2,
          (-inner ℝ (Ω : E3) (θ.grad x)) * (ut ν).val x Ω ∂sphereSurf) ∂S.μF) +
        t ^ 2 * (∫ ν, S.w ν * (
          (∫ x in S.Ω, ∫ Ω : S2, (uOdd ν).val x Ω * S.Ccoll ν x ((uOdd ν).val x) Ω ∂sphereSurf) +
          (∫ x in S.Ω, ∫ Ω : S2, (rSol ν x Ω) ^ 2 ∂sphereSurf) +
          S.BwallStar ν (uOdd ν)) ∂S.μF) := by
      refine ml_integral_quad_nonneg hadm.hint_freq (hadm.hint_Qflux θ hsol.hθ).2.1
        hsol.dual_adm.hint_freq (ae_of_all _ fun ν => ?_)
      have hfn := hfreq_nn ν
      have hw := (S.w_pos ν).le
      nlinarith
    unfold CoupledLinearSystem.Ddual CoupledLinearSystem.Qflux
    linarith [hcond_nn, hfreq_tot]
  -- Step 5: Discriminant inequality Q² ≤ D * G
  have hG_nn : 0 ≤ S.Gcoupled θ u := by
    have h0 := hpoly_nonneg qcSol uOdd rSol hsol.dual_adm 0
    rw [hD_eq_G] at h0
    linarith
  refine ⟨?_, ?_, hD_eq_G⟩
  · intro qc ut r hadm
    rw [hQ_indep qc ut r hadm]
    have hcs : (S.Qflux θ qc ut) ^ 2 ≤ S.Ddual qc ut r * S.Gcoupled θ u := by
      rcases eq_or_lt_of_le hG_nn with hG0 | hGp
      · have hQ0 : S.Qflux θ qc ut = 0 := by
          by_contra hne
          have hp := hpoly_nonneg qc ut r hadm ((S.Ddual qc ut r + 1) / (2 * S.Qflux θ qc ut))
          rw [← hG0] at hp
          have hsimp : 2 * ((S.Ddual qc ut r + 1) / (2 * S.Qflux θ qc ut)) * S.Qflux θ qc ut =
              S.Ddual qc ut r + 1 := by
            field_simp [hne]
          linarith
        rw [hQ0, ← hG0]; norm_num
      · have hp := hpoly_nonneg qc ut r hadm (S.Qflux θ qc ut / S.Gcoupled θ u)
        have hGne : S.Gcoupled θ u ≠ 0 := ne_of_gt hGp
        have halg : S.Ddual qc ut r - 2 * (S.Qflux θ qc ut / S.Gcoupled θ u) * S.Qflux θ qc ut +
            (S.Qflux θ qc ut / S.Gcoupled θ u) ^ 2 * S.Gcoupled θ u =
            (S.Ddual qc ut r * S.Gcoupled θ u - (S.Qflux θ qc ut) ^ 2) / S.Gcoupled θ u := by
          field_simp [hGne]; ring
        rw [halg, div_nonneg_iff] at hp
        rcases hp with ⟨hnum, _⟩ | ⟨_, hden⟩
        · linarith
        · linarith
    exact ⟨hcs, fun hDpos => (div_le_iff₀ hDpos).mpr (by linarith)⟩
  · exact hQ_indep qcSol uOdd rSol hsol.dual_adm

end RadiativeConductiveFiveLaws
