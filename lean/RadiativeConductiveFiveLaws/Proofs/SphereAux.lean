-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RadiativeConductiveFiveLaws.Defs
import Mathlib.Tactic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Spherical Measure, Lambertian Hemispherical Decomposition, and Specular Parity Helpers

Concrete real-analysis and measure-theory lemmas on `S² = Metric.sphere (0 : E3) 1` with
`sphereSurf = volume.toSphere`: total area `4π`, hemispherical flux integral `∫_{Ω·n>0} (Ω·n) = π`,
Lambertian orthogonal decomposition, dipole integral `∫_{S²} (Ω·a)² = (4π/3) ‖a‖²`,
specular reflection involution, and diffuse boundary parity algebra (Master Lemma 0, Step 2).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeConductiveFiveLaws

private lemma unit_norm (n : S2) : ‖(n : E3)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp n.property

private lemma unit_inner (n : S2) : inner ℝ (n : E3) (n : E3) = 1 := by
  rw [real_inner_self_eq_norm_sq, unit_norm, one_pow]

private lemma volume_unit_ball :
    (volume (Metric.ball (0 : E3) 1)).toReal = 4 / 3 * Real.pi := by
  have hΓ : Real.Gamma ((3 : ℝ) / 2 + 1) = 3 / 4 * Real.sqrt Real.pi := by
    rw [Real.Gamma_add_one (by norm_num : (3 : ℝ) / 2 ≠ 0)]
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num]
    rw [Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0),
      Real.Gamma_one_half_eq]
    ring
  have hp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hs := Real.sq_sqrt Real.pi_pos.le
  rw [EuclideanSpace.volume_ball]
  simp (disch := positivity) [hΓ, ENNReal.toReal_ofReal]
  field_simp
  <;> nlinarith [congrArg (fun x : ℝ => x * Real.sqrt Real.pi) hs]

/-- The total surface area of `S²` under `sphereSurf` is `4π`. -/
theorem sphereSurf_univ : (sphereSurf Set.univ).toReal = 4 * Real.pi := by
  rw [sphereSurf, Measure.toSphere_apply_univ, ENNReal.toReal_mul,
    finrank_euclideanSpace_fin, volume_unit_ball]
  norm_num
  <;> ring

private lemma sphere_finite : IsFiniteMeasure sphereSurf := by
  constructor
  apply lt_top_iff_ne_top.mpr
  intro h
  have h' := sphereSurf_univ
  rw [h, ENNReal.toReal_top] at h'
  nlinarith [Real.pi_pos]

private lemma sphere_compact : CompactSpace S2 :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E3) 1)

private lemma sphere_integrable {f : S2 → ℝ} (hf : Continuous f) :
    Integrable f sphereSurf := by
  letI : IsFiniteMeasure sphereSurf := sphere_finite
  letI : CompactSpace S2 := sphere_compact
  simpa only [IntegrableOn, Measure.restrict_univ] using
    hf.continuousOn.integrableOn_compact (μ := sphereSurf)
      (isCompact_univ : IsCompact (Set.univ : Set S2))

private lemma sphere_integral_one :
    (∫ _ : S2, (1 : ℝ) ∂sphereSurf) = 4 * Real.pi := by
  rw [integral_const, smul_eq_mul, mul_one]
  exact sphereSurf_univ

private def proj (a : E3) (Ω : S2) : ℝ :=
  inner ℝ (Ω : E3) a

private lemma proj_cont (a : E3) : Continuous (proj a) := by
  unfold proj
  fun_prop

private lemma hemi_meas (n : S2) : MeasurableSet (hemiPlus n) :=
  measurableSet_lt measurable_const (proj_cont (n : E3)).measurable

private def sphereAct (U : E3 ≃ₗᵢ[ℝ] E3) (Ω : S2) : S2 :=
  ⟨U (Ω : E3), mem_sphere_zero_iff_norm.mpr
    ((U.norm_map (Ω : E3)).trans (unit_norm Ω))⟩

private lemma sphereAct_meas (U : E3 ≃ₗᵢ[ℝ] E3) :
    Measurable (sphereAct U) := by
  unfold sphereAct
  apply Measurable.subtype_mk
  exact (U.continuous.comp continuous_subtype_val).measurable

private def sphereEquiv (U : E3 ≃ₗᵢ[ℝ] E3) : S2 ≃ᵐ S2 where
  toFun := sphereAct U
  invFun := sphereAct U.symm
  left_inv := by
    intro Ω
    apply Subtype.ext
    exact U.symm_apply_apply (Ω : E3)
  right_inv := by
    intro Ω
    apply Subtype.ext
    exact U.apply_symm_apply (Ω : E3)
  measurable_toFun := sphereAct_meas U
  measurable_invFun := sphereAct_meas U.symm

private def radialCone (s : Set S2) : Set E3 :=
  {x | ∃ Ω : S2, Ω ∈ s ∧ ∃ r : ℝ, r ∈ Ioo (0 : ℝ) 1 ∧ r • (Ω : E3) = x}

private lemma sphere_cone_measure (s : Set S2) (hs : MeasurableSet s) :
    sphereSurf s = 3 * volume (radialCone s) := by
  rw [sphereSurf, Measure.toSphere_apply' (μ := volume) hs,
    finrank_euclideanSpace_fin]
  norm_num only
  apply congrArg (fun t : Set E3 => (3 : ℝ≥0∞) * volume t)
  ext x
  constructor
  · rintro ⟨r, hr, y, ⟨Ω, hΩ, rfl⟩, rfl⟩
    exact ⟨Ω, hΩ, r, hr, rfl⟩
  · rintro ⟨Ω, hΩ, r, hr, rfl⟩
    exact ⟨r, hr, (Ω : E3), ⟨Ω, hΩ, rfl⟩, rfl⟩

private lemma cone_preimage (U : E3 ≃ₗᵢ[ℝ] E3) (s : Set S2) :
    radialCone (sphereAct U ⁻¹' s) = U ⁻¹' radialCone s := by
  ext x
  constructor
  · rintro ⟨Ω, hΩ, r, hr, rfl⟩
    refine ⟨sphereAct U Ω, hΩ, r, hr, ?_⟩
    change r • U (Ω : E3) = U (r • (Ω : E3))
    rw [map_smul]
  · rintro ⟨Ω, hΩ, r, hr, he⟩
    refine ⟨sphereAct U.symm Ω, ?_, r, hr, ?_⟩
    · change sphereAct U (sphereAct U.symm Ω) ∈ s
      have h : sphereAct U (sphereAct U.symm Ω) = Ω := by
        apply Subtype.ext
        exact U.apply_symm_apply (Ω : E3)
      rwa [h]
    · change r • U.symm (Ω : E3) = x
      apply U.injective
      rw [map_smul, U.apply_symm_apply]
      exact he

private lemma sphere_map (U : E3 ≃ₗᵢ[ℝ] E3) :
    Measure.map (sphereEquiv U) sphereSurf = sphereSurf := by
  ext s hs
  rw [Measure.map_apply (sphereEquiv U).measurable hs]
  change sphereSurf (sphereAct U ⁻¹' s) = sphereSurf s
  rw [sphere_cone_measure _ ((sphereAct_meas U) hs),
    sphere_cone_measure _ hs, cone_preimage]
  have he : MeasurableEmbedding (⇑U) :=
    U.toHomeomorph.measurableEmbedding
  have hm : Measure.map U volume = volume := U.measurePreserving.map_eq
  have hv : volume (U ⁻¹' radialCone s) = volume (radialCone s) := by
    rw [← he.map_apply, hm]
  rw [hv]

private lemma integral_sphereAct (U : E3 ≃ₗᵢ[ℝ] E3) (f : S2 → ℝ) :
    (∫ Ω : S2, f (sphereAct U Ω) ∂sphereSurf) =
      ∫ Ω : S2, f Ω ∂sphereSurf := by
  change (∫ Ω : S2, f (sphereEquiv U Ω) ∂sphereSurf) = _
  rw [← integral_map_equiv (sphereEquiv U) f, sphere_map]

private def antipodalIso : E3 ≃ₗᵢ[ℝ] E3 where
  toFun := fun x => -x
  invFun := fun x => -x
  left_inv := fun x => neg_neg x
  right_inv := fun x => neg_neg x
  map_add' := by
    intro x y
    simp [add_comm]
  map_smul' := by
    intro c x
    change -(c • x) = c • (-x)
    rw [smul_neg]
  norm_map' := fun x => norm_neg x

private lemma integral_negS2 (f : S2 → ℝ) :
    (∫ Ω : S2, f (negS2 Ω) ∂sphereSurf) =
      ∫ Ω : S2, f Ω ∂sphereSurf := by
  exact integral_sphereAct antipodalIso f

private def mirror (v x : E3) : E3 :=
  x - (2 * inner ℝ x v / inner ℝ v v) • v

private lemma mirror_dot (v x : E3) :
    inner ℝ (mirror v x) v = -inner ℝ x v := by
  by_cases hv : v = 0
  · simp [hv]
  have hv' : inner ℝ v v ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    positivity
  rw [mirror, inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ hv']
  ring

private lemma mirror_involutive (v : E3) : Function.Involutive (mirror v) := by
  intro x
  change mirror v x -
    (2 * inner ℝ (mirror v x) v / inner ℝ v v) • v = x
  rw [mirror_dot, mirror]
  rw [show 2 * -inner ℝ x v / inner ℝ v v =
    -(2 * inner ℝ x v / inner ℝ v v) by ring, neg_smul]
  abel

private lemma mirror_inner (v x y : E3) :
    inner ℝ (mirror v x) (mirror v y) = inner ℝ x y := by
  change inner ℝ (mirror v x)
    (y - (2 * inner ℝ y v / inner ℝ v v) • v) = _
  rw [inner_sub_right, inner_smul_right, mirror_dot, mirror,
    inner_sub_left, real_inner_smul_left, real_inner_comm v y]
  ring

private def mirrorIso (v : E3) : E3 ≃ₗᵢ[ℝ] E3 where
  toFun := mirror v
  invFun := mirror v
  left_inv := mirror_involutive v
  right_inv := mirror_involutive v
  map_add' := by
    intro x y
    simp only [mirror, inner_add_left, mul_add, add_div, add_smul]
    abel
  map_smul' := by
    intro c x
    change mirror v (c • x) = c • mirror v x
    simp only [mirror, real_inner_smul_left, smul_sub, smul_smul]
    rw [show 2 * (c * inner ℝ x v) / inner ℝ v v =
      c * (2 * inner ℝ x v / inner ℝ v v) by ring]
  norm_map' := by
    intro x
    have h := mirror_inner v x x
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

private lemma integral_mirror_odd (v : E3) (f : S2 → ℝ)
    (hf : ∀ Ω, f (sphereAct (mirrorIso v) Ω) = -f Ω) :
    (∫ Ω : S2, f Ω ∂sphereSurf) = 0 := by
  have h := integral_sphereAct (mirrorIso v) f
  simp only [hf, integral_neg] at h
  linarith

private lemma integral_perpendicular (a b : E3) (hab : inner ℝ a b = 0)
    (φ : ℝ → ℝ) :
    (∫ Ω : S2, proj b Ω * φ (proj a Ω) ∂sphereSurf) = 0 := by
  apply integral_mirror_odd b
  intro Ω
  have h₁ : proj b (sphereAct (mirrorIso b) Ω) = -proj b Ω :=
    mirror_dot b (Ω : E3)
  have h₂ : proj a (sphereAct (mirrorIso b) Ω) = proj a Ω := by
    change inner ℝ (mirror b (Ω : E3)) a = inner ℝ (Ω : E3) a
    have hba : inner ℝ b a = 0 := by
      rw [real_inner_comm]
      exact hab
    rw [mirror, inner_sub_left, real_inner_smul_left, hba, mul_zero, sub_zero]
  rw [h₁, h₂, neg_mul]

private lemma integral_derivative_zero (F D : ℝ → S2 → ℝ)
    (hF : ∀ s, Continuous (F s))
    (hD : Continuous (fun p : ℝ × S2 => D p.1 p.2))
    (hd : ∀ s Ω, HasDerivAt (fun r => F r Ω) (D s Ω) s)
    (hz : ∀ s, (∫ Ω : S2, F s Ω ∂sphereSurf) = 0) :
    (∫ Ω : S2, D 0 Ω ∂sphereSurf) = 0 := by
  letI : IsFiniteMeasure sphereSurf := sphere_finite
  letI : CompactSpace S2 := sphere_compact
  have hK : IsCompact (Icc (-1 : ℝ) 1 ×ˢ (Set.univ : Set S2)) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hD.continuousOn
  have hD0 : Continuous (D 0) := by
    have hc : Continuous (fun Ω : S2 => ((0 : ℝ), Ω)) := by fun_prop
    exact hD.comp hc
  have hs : Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) :=
    Icc_mem_nhds (by norm_num) (by norm_num)
  have hb : ∀ᵐ Ω ∂sphereSurf, ∀ s ∈ Icc (-1 : ℝ) 1, ‖D s Ω‖ ≤ C := by
    filter_upwards with Ω
    intro s h
    exact hC (s, Ω) ⟨h, Set.mem_univ Ω⟩
  have hd' : ∀ᵐ Ω ∂sphereSurf, ∀ s ∈ Icc (-1 : ℝ) 1,
      HasDerivAt (fun r => F r Ω) (D s Ω) s := by
    filter_upwards with Ω
    exact fun s _ => hd s Ω
  have hm : ∀ᶠ s in 𝓝 (0 : ℝ), AEStronglyMeasurable (F s) sphereSurf :=
    Eventually.of_forall fun s => (hF s).aestronglyMeasurable
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := sphereSurf) (F := F) (F' := D) (bound := fun _ => C)
    hs hm (sphere_integrable (hF 0)) hD0.aestronglyMeasurable
    hb (integrable_const C) hd').2
  have he : (fun s => ∫ Ω : S2, F s Ω ∂sphereSurf) = fun _ => (0 : ℝ) :=
    funext hz
  rw [he] at h
  exact h.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))

private def axis (i : Fin 3) : E3 := EuclideanSpace.single i 1

private lemma axis_inner (i : Fin 3) :
    inner ℝ (axis i) (axis i) = 1 := by
  rw [real_inner_self_eq_norm_sq]
  simp [axis]

private lemma sum_axis_inner (x y : E3) :
    (∑ i : Fin 3, inner ℝ x (axis i) * inner ℝ y (axis i)) =
      inner ℝ x y := by
  have h (z : E3) (i : Fin 3) : inner ℝ z (axis i) = z i := by
    simp [axis, EuclideanSpace.inner_single_right, Real.inner_apply]
  simp only [h]
  rw [PiLp.inner_apply]
  simp [Real.inner_apply, mul_comm]

private lemma sphere_moment_identity (n : S2) (φ d : ℝ → ℝ)
    (hd : Continuous d) (hφ : ∀ x, HasDerivAt φ (d x) x) :
    (∫ Ω : S2, ((1 - (proj (n : E3) Ω) ^ 2) * d (proj (n : E3) Ω) -
      2 * proj (n : E3) Ω * φ (proj (n : E3) Ω)) ∂sphereSurf) = 0 := by
  let t := proj (n : E3)
  let y (i : Fin 3) := proj (axis i)
  let c (i : Fin 3) := inner ℝ (n : E3) (axis i)
  let G (i : Fin 3) (Ω : S2) :=
    (c i * y i Ω - t Ω) * φ (t Ω) +
      (y i Ω - c i * t Ω) * (d (t Ω) * y i Ω)
  have hφc : Continuous φ :=
    continuous_iff_continuousAt.mpr fun x => (hφ x).continuousAt
  have ht : Continuous t := proj_cont _
  have hy (i : Fin 3) : Continuous (y i) := proj_cont _
  have hG (i : Fin 3) : Integrable (G i) sphereSurf := by
    apply sphere_integrable
    unfold G
    fun_prop
  have hz (i : Fin 3) : (∫ Ω : S2, G i Ω ∂sphereSurf) = 0 := by
    let F (s : ℝ) (Ω : S2) :=
      ((1 + s * c i) * y i Ω - (c i + s) * t Ω) *
        φ (t Ω + s * y i Ω)
    let D (s : ℝ) (Ω : S2) :=
      (c i * y i Ω - t Ω) * φ (t Ω + s * y i Ω) +
        ((1 + s * c i) * y i Ω - (c i + s) * t Ω) *
          (d (t Ω + s * y i Ω) * y i Ω)
    have hFc (s : ℝ) : Continuous (F s) := by
      unfold F
      fun_prop
    have hDc : Continuous (fun p : ℝ × S2 => D p.1 p.2) := by
      unfold D
      fun_prop
    have hderiv (s : ℝ) (Ω : S2) :
        HasDerivAt (fun r => F r Ω) (D s Ω) s := by
      have ha : HasDerivAt (fun r : ℝ => t Ω + r * y i Ω) (y i Ω) s := by
        simpa using (((hasDerivAt_id' s).mul_const (y i Ω)).const_add (t Ω))
      have hb : HasDerivAt
          (fun r : ℝ => (1 + r * c i) * y i Ω - (c i + r) * t Ω)
          (c i * y i Ω - t Ω) s := by
        have h :=
          ((((hasDerivAt_id' s).mul_const (c i)).const_add 1).mul_const (y i Ω)).sub
            (((hasDerivAt_id' s).const_add (c i)).mul_const (t Ω))
        simp only [one_mul, mul_one] at h
        exact h
      exact hb.mul ((hφ (t Ω + s * y i Ω)).comp s ha)
    have hzero (s : ℝ) : (∫ Ω : S2, F s Ω ∂sphereSurf) = 0 := by
      let a : E3 := (n : E3) + s • axis i
      let b : E3 := (1 + s * c i) • axis i - (c i + s) • (n : E3)
      have hab : inner ℝ a b = 0 := by
        have hac : inner ℝ (axis i) (n : E3) = c i := by
          unfold c
          rw [real_inner_comm]
        have hca : inner ℝ (n : E3) (axis i) = c i := rfl
        simp only [a, b, inner_sub_right, inner_smul_right, inner_add_left,
          real_inner_smul_left, unit_inner, axis_inner, hac, hca]
        ring
      have h := integral_perpendicular a b hab φ
      simpa only [a, b, F, t, y, proj, inner_sub_right, inner_add_right,
        inner_smul_right] using h
    have h := integral_derivative_zero F D hFc hDc hderiv hzero
    simpa only [D, G, zero_mul, add_zero, one_mul] using h
  have hsum : (fun Ω : S2 =>
      (1 - (proj (n : E3) Ω) ^ 2) * d (proj (n : E3) Ω) -
        2 * proj (n : E3) Ω * φ (proj (n : E3) Ω)) =
      fun Ω => ∑ i : Fin 3, G i Ω := by
    funext Ω
    have hcy : (∑ i : Fin 3, c i * y i Ω) = t Ω := by
      change (∑ i : Fin 3, inner ℝ (n : E3) (axis i) *
        inner ℝ (Ω : E3) (axis i)) = inner ℝ (Ω : E3) (n : E3)
      rw [sum_axis_inner, real_inner_comm]
    have hyy : (∑ i : Fin 3, y i Ω * y i Ω) = 1 := by
      change (∑ i : Fin 3, inner ℝ (Ω : E3) (axis i) *
        inner ℝ (Ω : E3) (axis i)) = 1
      rw [sum_axis_inner, unit_inner]
    change (1 - t Ω ^ 2) * d (t Ω) - 2 * t Ω * φ (t Ω) =
      ∑ i : Fin 3, G i Ω
    symm
    simp only [Fin.sum_univ_three, G] at hcy hyy ⊢
    linear_combination
      (φ (t Ω) - t Ω * d (t Ω)) * hcy + d (t Ω) * hyy
  rw [hsum, integral_finsetSum _ (fun i _ => hG i)]
  simp [hz]

private lemma sphere_moment_value (n : S2) (φ d : ℝ → ℝ)
    (hd : Continuous d) (hφ : ∀ x, HasDerivAt φ (d x) x)
    (f : S2 → ℝ) (hf : Integrable f sphereSurf) (k : ℝ)
    (he : ∀ Ω : S2,
      (1 - (proj (n : E3) Ω) ^ 2) * d (proj (n : E3) Ω) -
        2 * proj (n : E3) Ω * φ (proj (n : E3) Ω) = 1 - k * f Ω) :
    k * (∫ Ω : S2, f Ω ∂sphereSurf) = 4 * Real.pi := by
  letI : IsFiniteMeasure sphereSurf := sphere_finite
  have h := sphere_moment_identity n φ d hd hφ
  rw [funext he, integral_sub (integrable_const (1 : ℝ)) (hf.const_mul k),
    integral_const_mul, sphere_integral_one] at h
  exact (sub_eq_zero.mp h).symm

private lemma hasDerivAt_flux_aux (t : ℝ) :
    HasDerivAt (fun x : ℝ => x / (1 + |x|)) (1 / (1 + |t|) ^ 2) t := by
  by_cases ht : t = 0
  · subst t
    have hc : ContinuousAt (fun x : ℝ => (1 + |x|)⁻¹) 0 := by
      fun_prop (disch := positivity)
    have hl : Tendsto (fun x : ℝ => (1 + |x|)⁻¹)
        (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
      simpa using (hc.continuousWithinAt (s := ({0} : Set ℝ)ᶜ)).tendsto
    rw [hasDerivAt_iff_tendsto_slope]
    simp only [abs_zero, add_zero, one_pow, div_one]
    refine hl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x ≠ 0 := hx
    rw [slope_def_field]
    simp only [zero_div, sub_zero]
    field_simp
  · have habs : ∃ b : ℝ, HasDerivAt (fun x : ℝ => |x|) b t ∧ |t| = t * b := by
      rcases lt_or_gt_of_ne ht with h | h
      · refine ⟨-1, ?_, by rw [abs_of_neg h]; ring⟩
        apply (hasDerivAt_id' t).neg.congr_of_eventuallyEq
        filter_upwards [gt_mem_nhds h] with x hx
        exact abs_of_neg hx
      · refine ⟨1, ?_, by rw [abs_of_pos h, mul_one]⟩
        apply (hasDerivAt_id' t).congr_of_eventuallyEq
        filter_upwards [lt_mem_nhds h] with x hx
        exact abs_of_pos hx
    obtain ⟨b, hb, htb⟩ := habs
    have h := (hasDerivAt_id' t).div (hb.const_add 1)
      (show 1 + |t| ≠ 0 by positivity)
    simp only [one_mul, ← htb, add_sub_cancel_right] at h
    exact h

/-- The hemispherical Lambertian flux weight integrates to `π`:
`∫_{Ω·n > 0} (Ω · n) dΩ = π`. -/
theorem integral_hemiPlus_inner (n : S2) :
    ∫ Ω in hemiPlus n, inner ℝ (Ω : E3) (n : E3) ∂sphereSurf = Real.pi := by
  let φ : ℝ → ℝ := fun x => x / (1 + |x|) + 1
  let d : ℝ → ℝ := fun x => 1 / (1 + |x|) ^ 2
  let f : S2 → ℝ := (hemiPlus n).indicator (proj (n : E3))
  have hd : Continuous d := by
    unfold d
    fun_prop (disch := intros; positivity)
  have hφ (x : ℝ) : HasDerivAt φ (d x) x := by
    exact (hasDerivAt_flux_aux x).add_const 1
  have hf : Integrable f sphereSurf :=
    (sphere_integrable (proj_cont (n : E3))).indicator (hemi_meas n)
  have he (Ω : S2) :
      (1 - (proj (n : E3) Ω) ^ 2) * d (proj (n : E3) Ω) -
        2 * proj (n : E3) Ω * φ (proj (n : E3) Ω) = 1 - 4 * f Ω := by
    by_cases h : 0 < proj (n : E3) Ω
    · have hm : Ω ∈ hemiPlus n := h
      unfold f φ d
      rw [Set.indicator_of_mem hm, abs_of_pos h]
      have hp : 0 < 1 + proj (n : E3) Ω := by linarith
      field_simp
      <;> ring
    · have hm : Ω ∉ hemiPlus n := h
      have hn : proj (n : E3) Ω ≤ 0 := le_of_not_gt h
      unfold f φ d
      rw [Set.indicator_of_notMem hm, abs_of_nonpos hn]
      have hp : 0 < 1 + -proj (n : E3) Ω := by linarith
      field_simp
      <;> ring
  have h := sphere_moment_value n φ d hd hφ f hf 4 he
  unfold f at h
  rw [integral_indicator (hemi_meas n)] at h
  change (∫ Ω in hemiPlus n, proj (n : E3) Ω ∂sphereSurf) = Real.pi
  linarith

/-- The Lambertian hemispherical average of a constant function is that constant. -/
theorem lambertAvg_const (n : S2) (c : ℝ) : lambertAvg n (fun _ => c) = c := by
  unfold lambertAvg
  rw [integral_mul_const, integral_hemiPlus_inner]
  field_simp [Real.pi_ne_zero]

/-- Exact orthogonal hemispherical decomposition (Section 2, (H0)(5)):
`∫_{Ω·n>0} (Ω·n) f g dΩ = π f̄_Γ ḡ_Γ + ∫_{Ω·n>0} (Ω·n) (δf)(δg) dΩ`. -/
theorem integral_hemiPlus_orthog (n : S2) {f g : S2 → ℝ}
    (hf : Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (n : E3) * f Ω) (sphereSurf.restrict (hemiPlus n)))
    (hg : Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (n : E3) * g Ω) (sphereSurf.restrict (hemiPlus n)))
    (hfg : Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (n : E3) * f Ω * g Ω)
      (sphereSurf.restrict (hemiPlus n))) :
    ∫ Ω in hemiPlus n, inner ℝ (Ω : E3) (n : E3) * f Ω * g Ω ∂sphereSurf =
      Real.pi * lambertAvg n f * lambertAvg n g +
      ∫ Ω in hemiPlus n, inner ℝ (Ω : E3) (n : E3) *
        lambertFluct n f Ω * lambertFluct n g Ω ∂sphereSurf := by
  let μ := sphereSurf.restrict (hemiPlus n)
  let w := proj (n : E3)
  let A := lambertAvg n f
  let B := lambertAvg n g
  have hw : Integrable w μ := (sphere_integrable (proj_cont (n : E3))).restrict
  have hwπ : (∫ Ω, w Ω ∂μ) = Real.pi := integral_hemiPlus_inner n
  have hA : (∫ Ω, w Ω * f Ω ∂μ) = Real.pi * A := by
    unfold A lambertAvg
    change (∫ Ω, w Ω * f Ω ∂μ) =
      Real.pi * (1 / Real.pi * ∫ Ω, w Ω * f Ω ∂μ)
    field_simp [Real.pi_ne_zero]
  have hB : (∫ Ω, w Ω * g Ω ∂μ) = Real.pi * B := by
    unfold B lambertAvg
    change (∫ Ω, w Ω * g Ω ∂μ) =
      Real.pi * (1 / Real.pi * ∫ Ω, w Ω * g Ω ∂μ)
    field_simp [Real.pi_ne_zero]
  have he :
      (fun Ω : S2 => w Ω * lambertFluct n f Ω * lambertFluct n g Ω) =
      fun Ω => (w Ω * f Ω * g Ω - w Ω * f Ω * B) -
        w Ω * g Ω * A + w Ω * (A * B) := by
    funext Ω
    change w Ω * (f Ω - A) * (g Ω - B) = _
    ring
  change (∫ Ω, w Ω * f Ω * g Ω ∂μ) =
    Real.pi * A * B + ∫ Ω, w Ω * lambertFluct n f Ω * lambertFluct n g Ω ∂μ
  have hf' : Integrable (fun Ω => w Ω * f Ω) μ := hf
  have hg' : Integrable (fun Ω => w Ω * g Ω) μ := hg
  have hfg' : Integrable (fun Ω => w Ω * f Ω * g Ω) μ := hfg
  have h₁ : Integrable (fun Ω => w Ω * f Ω * g Ω - w Ω * f Ω * B) μ :=
    hfg'.sub (hf'.mul_const B)
  have h₂ : Integrable (fun Ω =>
      (w Ω * f Ω * g Ω - w Ω * f Ω * B) - w Ω * g Ω * A) μ :=
    h₁.sub (hg'.mul_const A)
  rw [he, integral_add h₂ (hw.mul_const (A * B)),
    integral_sub h₁ (hg'.mul_const A),
    integral_sub hfg' (hf'.mul_const B)]
  simp only [integral_mul_const, hA, hB, hwπ]
  ring

/-- Even-odd sphere integral reduction to twice the outgoing hemisphere:
for even `f` and odd `g`, `∫_{S²} (Ω·n) f g dΩ = 2 ∫_{Ω·n>0} (Ω·n) f g dΩ`. -/
theorem integral_sphere_even_odd (n : S2) {f g : S2 → ℝ}
    (hf : ∀ Ω, f (negS2 Ω) = f Ω) (hg : ∀ Ω, g (negS2 Ω) = -g Ω)
    (hint : Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (n : E3) * f Ω * g Ω) sphereSurf) :
    ∫ Ω : S2, inner ℝ (Ω : E3) (n : E3) * f Ω * g Ω ∂sphereSurf =
      2 * ∫ Ω in hemiPlus n, inner ℝ (Ω : E3) (n : E3) * f Ω * g Ω ∂sphereSurf := by
  let F (Ω : S2) := inner ℝ (Ω : E3) (n : E3) * f Ω * g Ω
  have hpar (Ω : S2) : F (negS2 Ω) = F Ω := by
    unfold F
    rw [hf, hg]
    change inner ℝ (-(Ω : E3)) (n : E3) * f Ω * -g Ω = _
    rw [inner_neg_left]
    ring
  have hneg (Ω : S2) :
      negS2 Ω ∈ hemiPlus n ↔ inner ℝ (Ω : E3) (n : E3) < 0 := by
    change 0 < inner ℝ (-(Ω : E3)) (n : E3) ↔ _
    rw [inner_neg_left, neg_pos]
  have hi : (hemiPlus n)ᶜ.indicator F =
      fun Ω => (hemiPlus n).indicator F (negS2 Ω) := by
    funext Ω
    rcases lt_trichotomy (inner ℝ (Ω : E3) (n : E3)) 0 with h | h | h
    · have hm : Ω ∈ (hemiPlus n)ᶜ := not_lt_of_ge h.le
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem ((hneg Ω).mpr h), hpar]
    · have hm : Ω ∈ (hemiPlus n)ᶜ := not_lt_of_ge h.le
      have hn : negS2 Ω ∉ hemiPlus n := by
        rw [hneg, h]
        exact lt_irrefl _
      rw [Set.indicator_of_mem hm, Set.indicator_of_notMem hn]
      simp [F, h]
    · have hm : Ω ∉ (hemiPlus n)ᶜ := fun hc => hc h
      have hn : negS2 Ω ∉ hemiPlus n :=
        fun hh => (not_lt_of_ge h.le) ((hneg Ω).mp hh)
      rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hn]
  have hc : (∫ Ω in (hemiPlus n)ᶜ, F Ω ∂sphereSurf) =
      ∫ Ω in hemiPlus n, F Ω ∂sphereSurf := by
    rw [← integral_indicator (hemi_meas n).compl,
      ← integral_indicator (hemi_meas n), hi]
    exact integral_negS2 ((hemiPlus n).indicator F)
  change (∫ Ω, F Ω ∂sphereSurf) =
    2 * ∫ Ω in hemiPlus n, F Ω ∂sphereSurf
  have hs : (∫ Ω in hemiPlus n, F Ω ∂sphereSurf) +
      (∫ Ω in (hemiPlus n)ᶜ, F Ω ∂sphereSurf) =
      ∫ Ω, F Ω ∂sphereSurf :=
    integral_add_compl (hemi_meas n) hint
  rw [hc] at hs
  linarith

/-- Specular boundary cancellation (Master Lemma 0, Step 2):
if `f` and `g` are invariant under specular reflection `Ω ↦ Ω_R`, then
`∫_{S²} (Ω·n) f(Ω) g(Ω) dΩ = 0`. -/
theorem integral_sphere_specular_zero (n : S2) (refl : S2 → S2)
    (hrefl : ∀ Ω, (refl Ω : E3) = reflectVec n Ω)
    {f g : S2 → ℝ}
    (hf : ∀ Ω, f (refl Ω) = f Ω) (hg : ∀ Ω, g (refl Ω) = g Ω)
    (hint : Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (n : E3) * f Ω * g Ω) sphereSurf) :
    ∫ Ω : S2, inner ℝ (Ω : E3) (n : E3) * f Ω * g Ω ∂sphereSurf = 0 := by
  have he (Ω : S2) : sphereAct (mirrorIso (n : E3)) Ω = refl Ω := by
    apply Subtype.ext
    change mirror (n : E3) (Ω : E3) = (refl Ω : E3)
    rw [hrefl, reflectVec, mirror, unit_inner, div_one]
  apply integral_mirror_odd (n : E3)
  intro Ω
  have hdot :
      inner ℝ (sphereAct (mirrorIso (n : E3)) Ω : E3) (n : E3) =
        -inner ℝ (Ω : E3) (n : E3) :=
    mirror_dot (n : E3) (Ω : E3)
  rw [hdot, he, hf, hg]
  ring

/-- Diffuse boundary parity relations (Master Lemma 0, Step 2):
from `u(-Ω) = ε θ_w + (1 - ε) ū_out` on `hemiPlus n` with `ε ∈ [0, 1]`, we obtain
`(2 - ε) ū⁻ = ε (ū⁺ - θ_w)` and `δu⁻ = δu⁺` on `hemiPlus n`. -/
theorem diffuse_boundary_parity (n : S2) {ε θw : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1)
    {u : S2 → ℝ}
    (hu_int : Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (n : E3) * u Ω)
      (sphereSurf.restrict (hemiPlus n)))
    (hu_neg_int : Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (n : E3) * u (negS2 Ω))
      (sphereSurf.restrict (hemiPlus n)))
    (hdiff : ∀ Ω ∈ hemiPlus n, u (negS2 Ω) = ε * θw + (1 - ε) * lambertAvg n u) :
    (2 - ε) * lambertAvg n (oddAng u) = ε * (lambertAvg n (evenAng u) - θw) ∧
    (∀ Ω ∈ hemiPlus n, lambertFluct n (oddAng u) Ω = lambertFluct n (evenAng u) Ω) := by
  let w := proj (n : E3)
  let μ := sphereSurf.restrict (hemiPlus n)
  let v : S2 → ℝ := fun Ω => u (negS2 Ω)
  have hu' : Integrable (fun Ω => w Ω * u Ω) μ := hu_int
  have hv' : Integrable (fun Ω => w Ω * v Ω) μ := hu_neg_int
  let C := ε * θw + (1 - ε) * lambertAvg n u
  have hv : lambertAvg n v = C := by
    calc
      lambertAvg n v = lambertAvg n (fun _ => C) := by
        unfold lambertAvg
        congr 1
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ := sphereSurf) (hemi_meas n)] with Ω hΩ
        change inner ℝ (Ω : E3) (n : E3) * u (negS2 Ω) =
          inner ℝ (Ω : E3) (n : E3) * C
        rw [hdiff Ω hΩ]
      _ = C := lambertAvg_const n C
  have he : lambertAvg n (evenAng u) =
      (lambertAvg n u + lambertAvg n v) / 2 := by
    have hfun : (fun Ω => w Ω * evenAng u Ω) =
        fun Ω => (1 / 2 : ℝ) * (w Ω * u Ω + w Ω * v Ω) := by
      funext Ω
      unfold evenAng v
      ring
    change 1 / Real.pi * (∫ Ω, w Ω * evenAng u Ω ∂μ) =
      (1 / Real.pi * (∫ Ω, w Ω * u Ω ∂μ) +
        1 / Real.pi * (∫ Ω, w Ω * v Ω ∂μ)) / 2
    rw [hfun, integral_const_mul, integral_add hu' hv']
    ring
  have ho : lambertAvg n (oddAng u) =
      (lambertAvg n u - lambertAvg n v) / 2 := by
    have hfun : (fun Ω => w Ω * oddAng u Ω) =
        fun Ω => (1 / 2 : ℝ) * (w Ω * u Ω - w Ω * v Ω) := by
      funext Ω
      unfold oddAng v
      ring
    change 1 / Real.pi * (∫ Ω, w Ω * oddAng u Ω ∂μ) =
      (1 / Real.pi * (∫ Ω, w Ω * u Ω ∂μ) -
        1 / Real.pi * (∫ Ω, w Ω * v Ω ∂μ)) / 2
    rw [hfun, integral_const_mul, integral_sub hu' hv']
    ring
  constructor
  · rw [ho, he, hv]
    unfold C
    ring
  · intro Ω hΩ
    unfold lambertFluct
    rw [ho, he, hv]
    unfold oddAng evenAng
    rw [hdiff Ω hΩ]
    unfold C
    ring

/-- Exact dipole angular integral `∫_{S²} (Ω · a)² dΩ = (4π / 3) ‖a‖²`. -/
theorem integral_sphere_dipole_sq (a : E3) :
    ∫ Ω : S2, (inner ℝ (Ω : E3) a) ^ 2 ∂sphereSurf = (4 * Real.pi / 3) * ‖a‖ ^ 2 := by
  by_cases ha : a = 0
  · simp [ha]
  have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  let n : S2 := ⟨‖a‖⁻¹ • a, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])⟩
  have ha' : ‖a‖ • (n : E3) = a := by
    change ‖a‖ • (‖a‖⁻¹ • a) = a
    rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
  have hi : Integrable (fun Ω => (proj (n : E3) Ω) ^ 2) sphereSurf :=
    sphere_integrable ((proj_cont (n : E3)).pow 2)
  have h := sphere_moment_value n (fun t => t) (fun _ => 1)
    continuous_const (fun x => hasDerivAt_id' x)
    (fun Ω => (proj (n : E3) Ω) ^ 2) hi 3 (by
      intro Ω
      ring)
  have hunit : (∫ Ω : S2, (inner ℝ (Ω : E3) (n : E3)) ^ 2 ∂sphereSurf) =
      4 * Real.pi / 3 := by
    change (∫ Ω : S2, (proj (n : E3) Ω) ^ 2 ∂sphereSurf) = _
    linarith
  calc
    (∫ Ω : S2, (inner ℝ (Ω : E3) a) ^ 2 ∂sphereSurf) =
        ∫ Ω : S2, ‖a‖ ^ 2 * (inner ℝ (Ω : E3) (n : E3)) ^ 2 ∂sphereSurf := by
      apply integral_congr_ae
      filter_upwards with Ω
      rw [← mul_pow, ← inner_smul_right, ha']
    _ = (4 * Real.pi / 3) * ‖a‖ ^ 2 := by
      rw [integral_const_mul, hunit, mul_comm]

/-- Exact odd-integrals vanish: for odd `g`, `∫_{S²} g dΩ = 0`. -/
theorem integral_sphere_odd_zero {g : S2 → ℝ} (hg : ∀ Ω, g (negS2 Ω) = -g Ω) :
    ∫ Ω : S2, g Ω ∂sphereSurf = 0 := by
  have h := integral_negS2 g
  simp only [hg, integral_neg] at h
  linarith

/-- Any continuous function on `S²` belongs to `L²(S²)`. -/
theorem isL2S2_of_continuous {f : S2 → ℝ} (hf : Continuous f) : IsL2S2 f :=
  ⟨hf.aestronglyMeasurable, sphere_integrable (hf.pow 2)⟩

/-- Constant functions on `S²` belong to `L²(S²)`. -/
theorem isL2S2_const (c : ℝ) : IsL2S2 (fun _ => c) :=
  isL2S2_of_continuous continuous_const

/-- Dipole functions `Ω ↦ Ω · a` on `S²` belong to `L²(S²)`. -/
theorem isL2S2_dipole (a : E3) : IsL2S2 (fun Ω => inner ℝ (Ω : E3) a) :=
  isL2S2_of_continuous (continuous_subtype_val.inner continuous_const)

/-- Scalar multiples preserve `L²(S²)`. -/
theorem isL2S2_smul (c : ℝ) {f : S2 → ℝ} (hf : IsL2S2 f) : IsL2S2 (fun Ω => c * f Ω) := by
  refine ⟨hf.1.const_mul c, ?_⟩
  have h : (fun Ω : S2 => (c * f Ω) ^ 2) = fun Ω => c ^ 2 * (f Ω) ^ 2 := by funext Ω; ring
  rw [h]
  exact hf.2.const_mul (c ^ 2)

/-- Differences preserve `L²(S²)`. -/
theorem isL2S2_sub {f g : S2 → ℝ} (hf : IsL2S2 f) (hg : IsL2S2 g) :
    IsL2S2 (fun Ω => f Ω - g Ω) := by
  refine ⟨hf.1.sub hg.1, ?_⟩
  have hdom : Integrable (fun Ω : S2 => 2 * (f Ω) ^ 2 + 2 * (g Ω) ^ 2) sphereSurf :=
    (hf.2.const_mul 2).add (hg.2.const_mul 2)
  refine hdom.mono' ((hf.1.sub hg.1).pow 2) (ae_of_all _ fun Ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (f Ω + g Ω)]

/-- Every function in `L²(S²)` is integrable on `S²` (finite measure). -/
theorem isL2S2_integrable {f : S2 → ℝ} (hf : IsL2S2 f) : Integrable f sphereSurf := by
  have h1 : Integrable (fun _ : S2 => (1 : ℝ)) sphereSurf := sphere_integrable continuous_const
  refine (h1.add hf.2).mono' hf.1 (ae_of_all _ fun Ω => ?_)
  change ‖f Ω‖ ≤ 1 + (f Ω) ^ 2
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs (f Ω), sq_nonneg (|f Ω| - 1)]

/-- Product of two `L²(S²)` functions is integrable on `S²`. -/
theorem isL2S2_mul_integrable {f g : S2 → ℝ} (hf : IsL2S2 f) (hg : IsL2S2 g) :
    Integrable (fun Ω => f Ω * g Ω) sphereSurf := by
  have hdom : Integrable (fun Ω : S2 => (f Ω) ^ 2 + (g Ω) ^ 2) sphereSurf := hf.2.add hg.2
  refine hdom.mono' (hf.1.mul hg.1) (ae_of_all _ fun Ω => ?_)
  change ‖f Ω * g Ω‖ ≤ (f Ω) ^ 2 + (g Ω) ^ 2
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_abs (f Ω), sq_abs (g Ω), sq_nonneg (|f Ω| - |g Ω|)]

end RadiativeConductiveFiveLaws
