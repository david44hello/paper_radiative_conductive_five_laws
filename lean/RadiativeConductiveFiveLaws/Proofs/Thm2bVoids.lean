-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RadiativeConductiveFiveLaws.Defs
public import RadiativeConductiveFiveLaws.Proofs.SphereAux
import Mathlib.Tactic
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Theorem 2(b): Void-Safe Finite Saturation Ceiling and 3D Security-Sphere Bound

Formalizes Theorem 2(b) (`thm:composite`, eqs. `eq:void_ceil`, `eq:security_sphere`):
1. Case (i) semitransparent solid matrix with transparent voids (`β_ν = 0` on `V_m`).
2. Case (ii) opaque solid matrix (`k_R^solid = 0`) with coupled opaque-cavity primal minimum
   principle `G_coupled = min J_P^{cav}` and temperature-uniform ceiling `G_∞^{void}`.
3. Concrete 3D Euclidean harmonic security-sphere Dirichlet energy calculation yielding
   `k_eff(T_0) ≤ k_s (1 + (1/|Ω|) ∑ 3 |B_m| / (1 - ρ_m)) ≤ k_s (1 + 3 φ_ball / (1 - ρ_max))`
   and exact match with the Hashin–Shtrikman coated-sphere benchmark `k_s (1 + 2φ) / (1 - φ)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeConductiveFiveLaws

set_option maxHeartbeats 600000

private lemma sphere_finite_thm2b : IsFiniteMeasure sphereSurf := by
  constructor
  apply lt_top_iff_ne_top.mpr
  intro h
  have h' := sphereSurf_univ
  rw [h, ENNReal.toReal_top] at h'
  linarith [Real.pi_pos]

private lemma shell_grad_norm_sq {L r R t : ℝ} (hL : 0 < L) (ht : 0 < t)
    (hρ : (r / R) ^ 3 ≠ 1) (Ω : S2) :
    ‖securityShellGrad L r R 0 (t • (Ω : E3))‖ ^ 2 =
      (1 / (L * (1 - (r / R) ^ 3))) ^ 2 *
        ((1 - r ^ 3 / t ^ 3) ^ 2 +
          (6 * (r ^ 3 / t ^ 3) + 3 * (r ^ 3 / t ^ 3) ^ 2) * ((Ω : E3) 0) ^ 2) := by
  let e0 : E3 := EuclideanSpace.single 0 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
  have hΩ_norm : ‖(Ω : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp Ω.2
  have hdist : ‖t • (Ω : E3)‖ = t := by
    rw [norm_smul, Real.norm_of_nonneg ht.le, hΩ_norm, mul_one]
  have hinner : inner ℝ e0 (Ω : E3) = (Ω : E3) 0 := by
    rw [real_inner_comm]
    simp [e0, EuclideanSpace.inner_single_right]
  have hinner2 : inner ℝ (Ω : E3) e0 = (Ω : E3) 0 := by
    simp [e0, EuclideanSpace.inner_single_right]
  have hcoord : (t • (Ω : E3)) 0 = t * (Ω : E3) 0 := rfl
  unfold securityShellGrad
  simp only [sub_zero, hdist, hcoord]
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
  have hnorm_inner :
      ‖(1 - r ^ 3 / t ^ 3) • e0 + (3 * r ^ 3 * (t * (Ω : E3) 0) / t ^ 5) • (t • (Ω : E3))‖ ^ 2 =
      (1 - r ^ 3 / t ^ 3) ^ 2 +
        (6 * (r ^ 3 / t ^ 3) + 3 * (r ^ 3 / t ^ 3) ^ 2) * ((Ω : E3) 0) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    have hvec : (3 * r ^ 3 * (t * (Ω : E3) 0) / t ^ 5) • (t • (Ω : E3)) =
        (3 * (r ^ 3 / t ^ 3) * (Ω : E3) 0) • (Ω : E3) := by
      rw [smul_smul]
      congr 1
      field_simp [ht.ne']
    rw [hvec]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      he0_norm, hΩ_norm, one_pow, mul_one, hinner, hinner2]
    ring
  rw [hnorm_inner]

private lemma sphere_coord0_sq_int :
    (∫ Ω : S2, ((Ω : E3) 0) ^ 2 ∂sphereSurf) = 4 * Real.pi / 3 := by
  have hcoord (v : E3) : inner ℝ v (EuclideanSpace.single 0 (1 : ℝ) : E3) = v 0 := by
    simp [EuclideanSpace.inner_single_right]
  have h := integral_sphere_dipole_sq (EuclideanSpace.single 0 (1 : ℝ))
  have hnorm : ‖(EuclideanSpace.single 0 (1 : ℝ) : E3)‖ = 1 := by simp [PiLp.norm_single]
  simp only [hcoord, hnorm, one_pow, mul_one] at h
  exact h

private lemma shell_ang_integral {L r R t : ℝ} (hL : 0 < L) (ht : 0 < t)
    (hρ : (r / R) ^ 3 ≠ 1) :
    (∫ Ω : S2, ‖securityShellGrad L r R 0 (t • (Ω : E3))‖ ^ 2 ∂sphereSurf) =
      (1 / (L * (1 - (r / R) ^ 3))) ^ 2 * (4 * Real.pi * (1 + 2 * (r ^ 3 / t ^ 3) ^ 2)) := by
  let : IsFiniteMeasure sphereSurf := sphere_finite_thm2b
  have hpt : (fun Ω : S2 => ‖securityShellGrad L r R 0 (t • (Ω : E3))‖ ^ 2) =
      fun Ω : S2 => (1 / (L * (1 - (r / R) ^ 3))) ^ 2 *
        ((1 - r ^ 3 / t ^ 3) ^ 2 +
          (6 * (r ^ 3 / t ^ 3) + 3 * (r ^ 3 / t ^ 3) ^ 2) * ((Ω : E3) 0) ^ 2) :=
    funext fun Ω => shell_grad_norm_sq hL ht hρ Ω
  have hc0 : Integrable (fun Ω : S2 => ((Ω : E3) 0) ^ 2) sphereSurf := by
    have hc : Continuous (fun Ω : S2 => ((Ω : E3) 0) ^ 2) := by
      have : (fun Ω : S2 => ((Ω : E3) 0) ^ 2) =
          fun Ω : S2 => (inner ℝ (Ω : E3) (EuclideanSpace.single 0 (1 : ℝ) : E3)) ^ 2 := by
        funext Ω; simp [EuclideanSpace.inner_single_right]
      rw [this]
      exact (continuous_subtypeVal.inner continuous_const).pow 2
    refine Integrable.of_bound hc.aestronglyMeasurable 1 (ae_of_all _ fun Ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : |((Ω : E3) 0)| ≤ 1 := by
      have hcoord : ((Ω : E3) 0) = inner ℝ (Ω : E3) (EuclideanSpace.single 0 (1 : ℝ) : E3) := by
        simp [EuclideanSpace.inner_single_right]
      rw [hcoord, ← Real.norm_eq_abs]
      calc ‖inner ℝ (Ω : E3) (EuclideanSpace.single 0 (1 : ℝ) : E3)‖
          ≤ ‖(Ω : E3)‖ * ‖(EuclideanSpace.single 0 (1 : ℝ) : E3)‖ := norm_inner_le_norm _ _
        _ = 1 := by rw [mem_sphere_zero_iff_norm.mp Ω.2, PiLp.norm_single]; norm_num
    nlinarith [sq_abs ((Ω : E3) 0), abs_nonneg ((Ω : E3) 0)]
  rw [hpt, integral_const_mul,
    integral_add (integrable_const _) (hc0.const_mul _),
    integral_const, Measure.real, sphereSurf_univ, smul_eq_mul,
    integral_const_mul, sphere_coord0_sq_int]
  ring

/-- **Concrete 3D harmonic security-sphere Dirichlet integral (Theorem 2b proof Step 2):**
For `L > 0`, `0 < r < R`, `c ∈ ℝ³`, and `ρ = (r/R)³`, the explicit harmonic shell gradient
`securityShellGrad L r R c x` satisfies
`∫_{r < ‖x - c‖ < R} ‖securityShellGrad L r R c x‖² dx = L⁻² (|B(c, R)| + 3 |B(c, r)| / (1 - ρ))`. -/
theorem security_sphere_shell_energy {L r R : ℝ} (c : E3)
    (hL : 0 < L) (hr : 0 < r) (hrR : r < R) :
    let ρ := (r / R) ^ 3
    let shell : Set E3 := {x : E3 | r < ‖x - c‖ ∧ ‖x - c‖ < R}
    (∫ x in shell, ‖securityShellGrad L r R c x‖ ^ 2) =
      (1 / L ^ 2) * ((4 * Real.pi / 3) * R ^ 3 +
        3 * ((4 * Real.pi / 3) * r ^ 3) / (1 - ρ)) := by
  intro ρ shell
  let : IsFiniteMeasure sphereSurf := sphere_finite_thm2b
  have hR : 0 < R := hr.trans hrR
  have hρ_lt : ρ < 1 := by
    dsimp [ρ]
    have h1 : r / R < 1 := (div_lt_one hR).mpr hrR
    have h0 : 0 ≤ r / R := by positivity
    nlinarith [pow_lt_pow_left₀ h1 h0 (by norm_num : (3 : ℕ) ≠ 0)]
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt
  have hρ_ne : ρ ≠ 1 := hρ_lt.ne
  let shell0 : Set E3 := {x : E3 | r < ‖x‖ ∧ ‖x‖ < R}
  have hshell0_meas : MeasurableSet shell0 :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
      |>.measurableSet
  have hshell_meas : MeasurableSet shell :=
    ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)).measurableSet
  -- Step 1: Translate x ↦ x + c
  have htrans : (∫ x in shell, ‖securityShellGrad L r R c x‖ ^ 2) =
      ∫ x in shell0, ‖securityShellGrad L r R 0 x‖ ^ 2 := by
    rw [← integral_indicator hshell_meas, ← integral_indicator hshell0_meas]
    have hshift := integral_add_right_eq_self (μ := (volume : Measure E3))
      (fun x : E3 => shell.indicator (fun y => ‖securityShellGrad L r R c y‖ ^ 2) x) c
    rw [← hshift]
    congr 1
    funext x
    have hmem : x + c ∈ shell ↔ x ∈ shell0 := by
      simp [shell, shell0]
    by_cases hx : x ∈ shell0
    · rw [Set.indicator_of_mem (hmem.mpr hx), Set.indicator_of_mem hx]
      simp [securityShellGrad]
    · rw [Set.indicator_of_notMem (mt hmem.mp hx), Set.indicator_of_notMem hx]
  rw [htrans, ← integral_indicator hshell0_meas]
  -- Step 2: Polar coordinates via Measure.measurePreserving_homeomorphUnitSphereProd
  let F : E3 → ℝ := shell0.indicator (fun x => ‖securityShellGrad L r R 0 x‖ ^ 2)
  have h0_sub : (∫ x : E3, F x) =
      ∫ x : ({(0 : E3)}ᶜ : Set E3), F x.val ∂((volume : Measure E3).comap (↑)) := by
    rw [integral_subtype_comap (measurableSet_singleton (0 : E3)).compl F,
      restrict_compl_singleton]
  have hdim : Module.finrank ℝ E3 - 1 = 2 := by
    rw [finrank_euclideanSpace_fin]
  let g : S2 × Ioi (0 : ℝ) → ℝ := fun p =>
    F ((homeomorphUnitSphereProd E3).symm p).val
  have hpolar : (∫ x : ({(0 : E3)}ᶜ : Set E3), F x.val ∂((volume : Measure E3).comap (↑))) =
      ∫ p : S2 × Ioi (0 : ℝ), g p ∂(sphereSurf.prod (Measure.volumeIoiPow 2)) := by
    have hmp := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
    rw [hdim] at hmp
    have hcomp := hmp.integral_comp (Homeomorph.measurableEmbedding (homeomorphUnitSphereProd E3)) g
    have hfe : (fun x : ({(0 : E3)}ᶜ : Set E3) => g (homeomorphUnitSphereProd E3 x)) = fun x => F x.val := by
      funext x
      dsimp only [g]
      rw [(homeomorphUnitSphereProd E3).symm_apply_apply]
    rw [hfe] at hcomp
    exact hcomp
  have hg_eval : ∀ p : S2 × Ioi (0 : ℝ),
      g p = if r < p.2.val ∧ p.2.val < R then
        ‖securityShellGrad L r R 0 (p.2.val • (p.1 : E3))‖ ^ 2 else 0 := by
    intro ⟨Ω, t⟩
    dsimp only [g, F]
    have hsymm : ((homeomorphUnitSphereProd E3).symm (Ω, t)).val = t.val • (Ω : E3) := rfl
    rw [hsymm]
    have hnorm : ‖t.val • (Ω : E3)‖ = t.val := by
      rw [norm_smul, Real.norm_of_nonneg t.2.out.le, mem_sphere_zero_iff_norm.mp Ω.2, mul_one]
    simp [Set.indicator, shell0, hnorm]
  -- Step 3: Integrability of g on S2 × Ioi 0 for Fubini
  have hg_int : Integrable g (sphereSurf.prod (Measure.volumeIoiPow 2)) := by
    let S : Set (S2 × Ioi (0 : ℝ)) := Set.univ ×ˢ {t : Ioi (0 : ℝ) | r < t.val ∧ t.val < R}
    have hS_meas : MeasurableSet S :=
      MeasurableSet.univ.prod ((isOpen_lt continuous_const continuous_subtypeVal).inter
        (isOpen_lt continuous_subtypeVal continuous_const)).measurableSet
    have hS_fin : (sphereSurf.prod (Measure.volumeIoiPow 2)) S < ⊤ := by
      rw [Measure.prod_prod]
      refine ENNReal.mul_lt_top (measure_lt_top sphereSurf Set.univ) ?_
      have hsub : {t : Ioi (0 : ℝ) | r < t.val ∧ t.val < R} ⊆ Iio ⟨R, hR⟩ := fun t ht => ht.2
      exact lt_of_le_of_lt (measure_mono hsub) (by rw [Measure.volumeIoiPow_apply_Iio]; exact ENNReal.ofReal_lt_top)
    have hg_meas : AEStronglyMeasurable g (sphereSurf.prod (Measure.volumeIoiPow 2)) := by
      have hc : Continuous (fun p : S2 × Ioi (0 : ℝ) =>
          (1 / (L * (1 - (r / R) ^ 3))) ^ 2 *
            ((1 - r ^ 3 / p.2.val ^ 3) ^ 2 +
              (6 * (r ^ 3 / p.2.val ^ 3) + 3 * (r ^ 3 / p.2.val ^ 3) ^ 2) * ((p.1 : E3) 0) ^ 2)) := by
        have ht_cont : Continuous (fun p : S2 × Ioi (0 : ℝ) => p.2.val) :=
          continuous_subtypeVal.comp continuous_snd
        have ht_ne : ∀ p : S2 × Ioi (0 : ℝ), p.2.val ^ 3 ≠ 0 := fun p => pow_ne_zero 3 p.2.2.out.ne'
        have ha_cont : Continuous (fun p : S2 × Ioi (0 : ℝ) => r ^ 3 / p.2.val ^ 3) :=
          continuous_const.div (ht_cont.pow 3) ht_ne
        have hμ_cont : Continuous (fun p : S2 × Ioi (0 : ℝ) => ((p.1 : E3) 0)) := by
          have : (fun p : S2 × Ioi (0 : ℝ) => ((p.1 : E3) 0)) =
              fun p => inner ℝ (p.1 : E3) (EuclideanSpace.single 0 (1 : ℝ) : E3) := by
            funext p; simp [EuclideanSpace.inner_single_right]
          rw [this]
          exact (continuous_subtypeVal.comp continuous_fst).inner continuous_const
        exact continuous_const.mul
          (((continuous_const.sub ha_cont).pow 2).add
            (((continuous_const.mul ha_cont).add (continuous_const.mul (ha_cont.pow 2))).mul (hμ_cont.pow 2)))
      have heq : g = S.indicator (fun p => (1 / (L * (1 - (r / R) ^ 3))) ^ 2 *
            ((1 - r ^ 3 / p.2.val ^ 3) ^ 2 +
              (6 * (r ^ 3 / p.2.val ^ 3) + 3 * (r ^ 3 / p.2.val ^ 3) ^ 2) * ((p.1 : E3) 0) ^ 2)) := by
        funext p
        rw [hg_eval p]
        by_cases hp : r < p.2.val ∧ p.2.val < R
        · have hmem : p ∈ S := ⟨Set.mem_univ _, hp⟩
          rw [if_pos hp, Set.indicator_of_mem hmem]
          exact shell_grad_norm_sq hL p.2.2.out hρ_ne p.1
        · have hnot : p ∉ S := fun h => hp h.2
          rw [if_neg hp, Set.indicator_of_notMem hnot]
      rw [heq]
      exact (hc.measurable.indicator hS_meas).aestronglyMeasurable
    let B : ℝ := (1 / (L * (1 - ρ))) ^ 2 * 12
    have hg_bdd : ∀ p : S2 × Ioi (0 : ℝ), ‖g p‖ ≤ S.indicator (fun _ => B) p := by
      intro ⟨Ω, t⟩
      rw [hg_eval (Ω, t)]
      by_cases ht : r < t.val ∧ t.val < R
      · have hmem : (Ω, t) ∈ S := ⟨Set.mem_univ _, ht⟩
        rw [if_pos ht, Set.indicator_of_mem hmem, Real.norm_of_nonneg (sq_nonneg _),
          shell_grad_norm_sq hL t.2.out hρ_ne Ω]
        have ha0 : 0 ≤ r ^ 3 / t.val ^ 3 := by positivity [t.2.out]
        have ha1 : r ^ 3 / t.val ^ 3 ≤ 1 := (div_le_one (pow_pos t.2.out 3)).mpr
          (pow_le_pow_left₀ hr.le ht.1.le 3)
        have hμ : ((Ω : E3) 0) ^ 2 ≤ 1 := by
          have h1 : |((Ω : E3) 0)| ≤ 1 := by
            have hcoord : ((Ω : E3) 0) = inner ℝ (Ω : E3) (EuclideanSpace.single 0 (1 : ℝ) : E3) := by
              simp [EuclideanSpace.inner_single_right]
            rw [hcoord, ← Real.norm_eq_abs]
            calc ‖inner ℝ (Ω : E3) (EuclideanSpace.single 0 (1 : ℝ) : E3)‖
                ≤ ‖(Ω : E3)‖ * ‖(EuclideanSpace.single 0 (1 : ℝ) : E3)‖ := norm_inner_le_norm _ _
              _ = 1 := by rw [mem_sphere_zero_iff_norm.mp Ω.2, PiLp.norm_single]; norm_num
          nlinarith [sq_abs ((Ω : E3) 0), abs_nonneg ((Ω : E3) 0)]
        have hinner_le : (1 - r ^ 3 / t.val ^ 3) ^ 2 +
            (6 * (r ^ 3 / t.val ^ 3) + 3 * (r ^ 3 / t.val ^ 3) ^ 2) * ((Ω : E3) 0) ^ 2 ≤ 12 := by
          nlinarith [sq_nonneg ((Ω : E3) 0)]
        exact mul_le_mul_of_nonneg_left hinner_le (sq_nonneg _)
      · have hnot : (Ω, t) ∉ S := fun h => ht h.2
        rw [if_neg ht, Set.indicator_of_notMem hnot, norm_zero]
    have hB_int : Integrable (S.indicator (fun _ => B)) (sphereSurf.prod (Measure.volumeIoiPow 2)) :=
      integrable_indicator_iff hS_meas |>.mpr (integrableOn_const hS_fin.ne)
    exact hB_int.mono' hg_meas (ae_of_all _ hg_bdd)
  -- Step 4: Fubini + angular integral + 1D radial FTC
  rw [h0_sub, hpolar, integral_prod_symm g hg_int]
  have hinner_eq : (fun t : Ioi (0 : ℝ) => ∫ Ω : S2, g (Ω, t) ∂sphereSurf) =
      fun t => if r < t.val ∧ t.val < R then
        (1 / (L * (1 - ρ))) ^ 2 * (4 * Real.pi * (1 + 2 * (r ^ 3 / t.val ^ 3) ^ 2)) else 0 := by
    funext t
    by_cases ht : r < t.val ∧ t.val < R
    · rw [if_pos ht]
      have hf : (fun Ω : S2 => g (Ω, t)) = fun Ω : S2 => ‖securityShellGrad L r R 0 (t.val • (Ω : E3))‖ ^ 2 := by
        funext Ω; rw [hg_eval (Ω, t), if_pos ht]
      rw [hf]
      exact shell_ang_integral hL t.2.out hρ_ne
    · rw [if_neg ht]
      have hf : (fun Ω : S2 => g (Ω, t)) = fun _ => 0 := by
        funext Ω; rw [hg_eval (Ω, t), if_neg ht]
      rw [hf, integral_zero]
  rw [hinner_eq]
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul ((measurable_subtypeVal.pow_const 2).real_toNNReal),
    integral_subtype_comap measurableSet_Ioi
      (fun t : ℝ => Real.toNNReal (t ^ 2) •
        (if r < t ∧ t < R then (1 / (L * (1 - ρ))) ^ 2 * (4 * Real.pi * (1 + 2 * (r ^ 3 / t ^ 3) ^ 2)) else 0))]
  have hrad_ind : (∫ t in Ioi (0 : ℝ), Real.toNNReal (t ^ 2) •
      (if r < t ∧ t < R then (1 / (L * (1 - ρ))) ^ 2 * (4 * Real.pi * (1 + 2 * (r ^ 3 / t ^ 3) ^ 2)) else 0)) =
      ∫ t in Ioc r R, (1 / (L * (1 - ρ))) ^ 2 * (4 * Real.pi * (t ^ 2 + 2 * r ^ 6 / t ^ 4)) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    have hae : (Ioi (0 : ℝ)).indicator (fun t : ℝ => Real.toNNReal (t ^ 2) •
        (if r < t ∧ t < R then (1 / (L * (1 - ρ))) ^ 2 * (4 * Real.pi * (1 + 2 * (r ^ 3 / t ^ 3) ^ 2)) else 0)) =ᵐ[volume]
      (Ioc r R).indicator (fun t : ℝ => (1 / (L * (1 - ρ))) ^ 2 * (4 * Real.pi * (t ^ 2 + 2 * r ^ 6 / t ^ 4))) := by
      have hneR : ∀ᵐ t : ℝ ∂volume, t ≠ R := by
        rw [ae_iff]; simp
      filter_upwards [hneR] with t htR
      by_cases hrt : r < t ∧ t < R
      · have hpos : 0 < t := hr.trans hrt.1
        have hmem_ioi : t ∈ Ioi (0 : ℝ) := hpos
        have hmem_ioc : t ∈ Ioc r R := ⟨hrt.1, hrt.2.le⟩
        rw [Set.indicator_of_mem hmem_ioi, if_pos hrt, Set.indicator_of_mem hmem_ioc,
          NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg t), smul_eq_mul]
        field_simp [hpos.ne']
      · have hnot_ioc : t ∉ Ioc r R := by
          rintro ⟨h1, h2⟩
          exact hrt ⟨h1, lt_of_le_of_ne h2 htR⟩
        rw [Set.indicator_of_notMem hnot_ioc]
        by_cases hpos : t ∈ Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem hpos, if_neg hrt, smul_zero]
        · rw [Set.indicator_of_notMem hpos]
    exact integral_congr_ae hae
  rw [hrad_ind, ← intervalIntegral.integral_of_le hrR.le,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hFTC : (∫ t in r..R, (t ^ 2 + 2 * r ^ 6 / t ^ 4)) =
      (R ^ 3 - r ^ 3) / 3 + (2 * r ^ 6 / 3) * (1 / r ^ 3 - 1 / R ^ 3) := by
    have hc : ContinuousOn (fun t : ℝ => t ^ 2 + 2 * r ^ 6 / t ^ 4) (Icc r R) := by
      refine (continuousOn_pow 2).add (continuousOn_const.div (continuousOn_pow 4) ?_)
      intro t ht; exact pow_ne_zero 4 (lt_of_lt_of_le hr ht.1).ne'
    have hd : ∀ t ∈ uIcc r R,
        HasDerivAt (fun s : ℝ => s ^ 3 / 3 - 2 * r ^ 6 / (3 * s ^ 3))
          (t ^ 2 + 2 * r ^ 6 / t ^ 4) t := by
      intro t ht
      rw [uIcc_of_le hrR.le] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le hr ht.1
      have h1 : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t := by
        convert ((hasDerivAt_pow 3 t).div_const (3 : ℝ)) using 1; ring
      have h2 : HasDerivAt (fun s : ℝ => 2 * r ^ 6 / (3 * s ^ 3))
          (-(2 * r ^ 6 / t ^ 4)) t := by
        have hp := (hasDerivAt_pow 3 t).const_mul (3 : ℝ)
        have hq := (hasDerivAt_const t (2 * r ^ 6)).div hp (by positivity)
        convert hq using 1
        field_simp [ht_pos.ne']; ring
      convert h1.sub h2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc hrR.le)]
    field_simp [hr.ne', hR.ne']; ring
  rw [hFTC]
  have h1ρ' : 1 - (r / R) ^ 3 ≠ 0 := h1ρ.ne'
  have hRr3 : R ^ 3 - r ^ 3 ≠ 0 :=
    (sub_pos.mpr (pow_lt_pow_left₀ hrR hr.le (by norm_num : (3 : ℕ) ≠ 0))).ne'
  dsimp only [ρ]
  field_simp [hL.ne', hr.ne', hR.ne', h1ρ', hRr3]
  ring

private lemma matQuad_add_symm (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsSymm) (u v : E3) :
    matQuad A (u + v) = matQuad A u + 2 * matBilin A u v + matQuad A v := by
  have hsym : matBilin A v u = matBilin A u v := by
    unfold matBilin
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    have hji : A j i = A i j := by
      have h := congrFun (congrFun hA.eq i) j
      simpa [Matrix.transpose_apply] using h
    rw [hji]; ring
  have hexp : matQuad A (u + v) = matQuad A u + matBilin A u v + matBilin A v u + matQuad A v := by
    unfold matQuad matBilin
    simp only [PiLp.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
    ring
  linarith

private lemma dipole_csqrtM_energy_2b
    {Freq Bdry : Type*} [MeasurableSpace Freq] [MeasurableSpace Bdry]
    (S : CoupledLinearSystem Freq Bdry) (ν : Freq) (x : E3) (a : E3)
    (hβ : 0 < S.βtr ν x) :
    let v : S2 → ℝ := fun Ω => (1 / S.βtr ν x) * S.CsqrtM ν x (fun ω => inner ℝ (ω : E3) a) Ω
    (∀ Ω, v (negS2 Ω) = -v Ω) ∧
    (∀ Ω, S.CsqrtM ν x v Ω = inner ℝ (Ω : E3) a) ∧
    (∫ Ω : S2, (v Ω) ^ 2 ∂sphereSurf) = (4 * Real.pi / (3 * S.βtr ν x)) * ‖a‖ ^ 2 := by
  intro v
  have hodd_dip : ∀ ω : S2, inner ℝ (negS2 ω : E3) a = -inner ℝ (ω : E3) a := by
    intro ω; change inner ℝ (-(ω : E3)) a = -inner ℝ (ω : E3) a; rw [inner_neg_left]
  refine ⟨?_, ?_, ?_⟩
  · intro Ω; dsimp only [v]; rw [S.CsqrtM_odd ν x _ (isL2S2_dipole a) hodd_dip Ω]; ring
  · intro Ω; dsimp only [v]
    rw [S.CsqrtM_smul ν x (1 / S.βtr ν x) _ (S.CsqrtM_L2 ν x _ (isL2S2_dipole a)) Ω,
      S.CsqrtM_sq_apply ν x _ (isL2S2_dipole a) hodd_dip Ω, S.Ccoll_dipole ν x a Ω]
    change (1 / S.βtr ν x) * (S.βtr ν x * inner ℝ (Ω : E3) a) = inner ℝ (Ω : E3) a
    field_simp [hβ.ne']
  · have hsq_fun : (fun Ω : S2 => (v Ω) ^ 2) =
        fun Ω => (1 / S.βtr ν x) ^ 2 *
          (S.CsqrtM ν x (fun ω => inner ℝ (ω : E3) a) Ω *
           S.CsqrtM ν x (fun ω => inner ℝ (ω : E3) a) Ω) := by
      funext Ω; dsimp only [v]; ring
    rw [hsq_fun, integral_const_mul,
      S.CsqrtM_sq ν x _ _ (isL2S2_dipole a) (isL2S2_dipole a) hodd_dip hodd_dip]
    have h1 : (fun Ω : S2 => inner ℝ (Ω : E3) a * inner ℝ (Ω : E3) a) =
        fun Ω : S2 => (inner ℝ (Ω : E3) a) ^ 2 := by funext Ω; ring
    have h2 : ∀ Ω : S2, S.σs ν x * (inner ℝ (Ω : E3) a *
          (inner ℝ (Ω : E3) a - (1 / (4 * Real.pi)) *
            ∫ Ω' : S2, S.Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * inner ℝ (Ω' : E3) a ∂sphereSurf)) =
        (S.βtr ν x - S.κ ν x) * (inner ℝ (Ω : E3) a) ^ 2 := by
      intro Ω
      have hd := S.Ccoll_dipole ν x a Ω
      change S.κ ν x * inner ℝ (Ω : E3) a +
        S.σs ν x * (inner ℝ (Ω : E3) a - (1 / (4 * Real.pi)) *
          ∫ Ω' : S2, S.Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * inner ℝ (Ω' : E3) a ∂sphereSurf) =
        S.βtr ν x * inner ℝ (Ω : E3) a at hd
      have hs : S.σs ν x * (inner ℝ (Ω : E3) a - (1 / (4 * Real.pi)) *
          ∫ Ω' : S2, S.Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * inner ℝ (Ω' : E3) a ∂sphereSurf) =
        (S.βtr ν x - S.κ ν x) * inner ℝ (Ω : E3) a := by linarith
      calc _ = inner ℝ (Ω : E3) a * (S.σs ν x * (inner ℝ (Ω : E3) a - (1 / (4 * Real.pi)) *
            ∫ Ω' : S2, S.Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * inner ℝ (Ω' : E3) a ∂sphereSurf)) := by ring
        _ = inner ℝ (Ω : E3) a * ((S.βtr ν x - S.κ ν x) * inner ℝ (Ω : E3) a) := by rw [hs]
        _ = _ := by ring
    have hcomb :
        S.κ ν x * (∫ Ω : S2, inner ℝ (Ω : E3) a * inner ℝ (Ω : E3) a ∂sphereSurf) +
        S.σs ν x * (∫ Ω : S2, inner ℝ (Ω : E3) a *
          (inner ℝ (Ω : E3) a - (1 / (4 * Real.pi)) *
            ∫ Ω' : S2, S.Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * inner ℝ (Ω' : E3) a ∂sphereSurf) ∂sphereSurf) =
        S.βtr ν x * (∫ Ω : S2, (inner ℝ (Ω : E3) a) ^ 2 ∂sphereSurf) := by
      rw [h1, ← integral_const_mul (S.σs ν x)]
      have h2' : (fun Ω : S2 => S.σs ν x * (inner ℝ (Ω : E3) a *
            (inner ℝ (Ω : E3) a - (1 / (4 * Real.pi)) *
              ∫ Ω' : S2, S.Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * inner ℝ (Ω' : E3) a ∂sphereSurf))) =
          fun Ω : S2 => (S.βtr ν x - S.κ ν x) * (inner ℝ (Ω : E3) a) ^ 2 := funext h2
      rw [h2', integral_const_mul]; ring
    rw [hcomb, integral_sphere_dipole_sq a]
    field_simp [hβ.ne']

/-- **Theorem 2(b) (`thm:composite`, eqs. `eq:void_ceil`, `eq:security_sphere`):**
1. **Semitransparent solid with voids (case (i)):** Testing `J_P` with any `θ̃ ∈ H¹_{bc}(Ω)`
   having `∇θ̃ = 0` on `⋃_m V_m` (where `β_ν = 0`) bounds `G_coupled` by the finite solid-only
   Rosseland functional `∫_{Ω_solid} ∇θ̃ · (k_c + k_R^{solid} I) ∇θ̃`.
2. **Opaque solid with transparent cavities (case (ii)):** From weak flux continuity, cavity
   Green's identity (`hcav_green_zero`, for cavity-constant `ξ` and `ξ = u⁺`), and diffuse
   cavity BC (`hcav_diffuse`), shows that any `θ̃` constant on each cavity boundary yields
   `G_op ≤ ∫_{Ω_solid} ∇θ̃ · k_c ∇θ̃`, independent of `T_0`.
3. **3D security-sphere ceiling (`eq:security_sphere`) & coated-sphere match:** Given the
   glued trial-function upper bound on `k_eff` over `M` concentric shells `0 < r_m < R_m`,
   evaluates the harmonic shell Dirichlet energy to prove
   `k_eff ≤ k_s (1 + (1/|Ω|) ∑_m 3|B_m|/(1 - ρ_m)) ≤ k_s (1 + 3 φ_ball / (1 - ρ_max))`,
   matching `k_s (1 + 2φ)/(1 - φ)` at `ρ_m = φ`. -/
theorem thm2b_void_saturation_and_security_sphere
    {Freq Bdry : Type*} [MeasurableSpace Freq] [MeasurableSpace Bdry]
    -- Part (i) semitransparent solid with voids:
    (S : CoupledLinearSystem Freq Bdry)
    (Ωsolid Vunion : Set E3) (hΩ_split : S.Ω = Ωsolid ∪ Vunion) (hΩ_disj : Disjoint Ωsolid Vunion)
    (hΩs_meas : MeasurableSet Ωsolid) (hV_meas : MeasurableSet Vunion)
    (hvoid : ∀ ν, ∀ x ∈ Vunion, S.β ν x = 0)
    (hβtr_solid_pos : ∀ ν, ∀ x ∈ Ωsolid, 0 < S.βtr ν x)
    (_hkR_solid_int : ∀ x ∈ Ωsolid, Integrable (fun ν => (4 * Real.pi * S.w ν) / (3 * S.βtr ν x)) S.μF)
    (Glin : ℝ)
    (hprimal_lin : ∀ θt ut vt, S.PrimalAdmissible θt ut vt → Glin ≤ S.JP θt ut vt)
    -- Part (ii) opaque solid with cavities (weak flux continuity + Cessenat cavity Green + diffuse BC):
    (C : OpaqueCavitySystem Freq Bdry)
    (Gop : ℝ) (θop : H1Field Bdry) (hθop : C.IsH1bcSolid θop)
    (uOp : Fin C.M → Freq → Bdry → S2 → ℝ)
    (hGop_flux : Gop = (∫ x in C.Ωsolid, matQuad (C.kc x) (θop.grad x)) -
      ∑ m : Fin C.M, ∫ ν, (C.w ν * ∫ b in C.voidDiff m,
        (θop.tr b * ∫ Ω : S2, inner ℝ (Ω : E3) (C.normal m b : E3) *
          oddAng (uOp m ν b) Ω ∂sphereSurf) ∂C.μB) ∂C.μF)
    (hcav_weak_flux : ∀ η : H1Field Bdry, C.IsH10Solid η →
      (∫ x in C.Ωsolid, matBilin (C.kc x) (η.grad x) (θop.grad x)) -
      ∑ m : Fin C.M, ∫ ν, (C.w ν * ∫ b in C.voidDiff m,
        (η.tr b * ∫ Ω : S2, inner ℝ (Ω : E3) (C.normal m b : E3) *
          oddAng (uOp m ν b) Ω ∂sphereSurf) ∂C.μB) ∂C.μF = 0)
    (hcav_green_zero : ∀ (m : Fin C.M) (ν : Freq) (ξ : Bdry → S2 → ℝ),
      (∀ b Ω, ξ b (negS2 Ω) = ξ b Ω) →
      (∃ c : ℝ, ∀ b ∈ C.voidDiff m, ξ b = fun _ => c) ∨
        (∀ b ∈ C.voidDiff m, ξ b = evenAng (uOp m ν b)) →
      ∫ b in C.voidDiff m, (∫ Ω : S2, inner ℝ (Ω : E3) (C.normal m b : E3) *
        ξ b Ω * oddAng (uOp m ν b) Ω ∂sphereSurf) ∂C.μB = 0)
    (hcav_diffuse : ∀ m ν, ∀ b ∈ C.voidDiff m, ∀ Ω ∈ hemiPlus (C.normal m b),
      uOp m ν b (negS2 Ω) = C.εm m ν b * θop.tr b +
        (1 - C.εm m ν b) * lambertAvg (C.normal m b) (uOp m ν b))
    (hcav_ang_int : ∀ m ν, ∀ b ∈ C.voidDiff m,
      Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (C.normal m b : E3) * uOp m ν b Ω)
        (sphereSurf.restrict (hemiPlus (C.normal m b))) ∧
      Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (C.normal m b : E3) * uOp m ν b (negS2 Ω))
        (sphereSurf.restrict (hemiPlus (C.normal m b))) ∧
      Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (C.normal m b : E3) *
        evenAng (uOp m ν b) Ω * oddAng (uOp m ν b) Ω) sphereSurf ∧
      Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (C.normal m b : E3) *
        oddAng (uOp m ν b) Ω) sphereSurf)
    (hcav_int : ∀ θt : H1Field Bdry, C.IsH1bcSolid θt →
      Integrable (fun x => matQuad (C.kc x) (θt.grad x)) (volume.restrict C.Ωsolid) ∧
      Integrable (fun x => matQuad (C.kc x) (θop.grad x)) (volume.restrict C.Ωsolid) ∧
      Integrable (fun x => matBilin (C.kc x) (θt.grad x - θop.grad x) (θop.grad x))
        (volume.restrict C.Ωsolid) ∧
      Integrable (fun x => matQuad (C.kc x) (θt.grad x - θop.grad x)) (volume.restrict C.Ωsolid) ∧
      (∀ m ν, Integrable (fun b => θop.tr b * ∫ Ω : S2, inner ℝ (Ω : E3) (C.normal m b : E3) *
        oddAng (uOp m ν b) Ω ∂sphereSurf) (C.μB.restrict (C.voidDiff m))) ∧
      (∀ m ν, Integrable (fun b => θt.tr b * ∫ Ω : S2, inner ℝ (Ω : E3) (C.normal m b : E3) *
        oddAng (uOp m ν b) Ω ∂sphereSurf) (C.μB.restrict (C.voidDiff m))) ∧
      (∀ m, Integrable (fun ν => C.w ν * ∫ b in C.voidDiff m,
        (θop.tr b * ∫ Ω : S2, inner ℝ (Ω : E3) (C.normal m b : E3) *
          oddAng (uOp m ν b) Ω ∂sphereSurf) ∂C.μB) C.μF) ∧
      (∀ m, Integrable (fun ν => C.w ν * ∫ b in C.voidDiff m,
        (θt.tr b * ∫ Ω : S2, inner ℝ (Ω : E3) (C.normal m b : E3) *
          oddAng (uOp m ν b) Ω ∂sphereSurf) ∂C.μB) C.μF) ∧
      (∀ m ν, Integrable (fun b => ∫ Ω : S2, inner ℝ (Ω : E3) (C.normal m b : E3) *
        evenAng (uOp m ν b) Ω * oddAng (uOp m ν b) Ω ∂sphereSurf) (C.μB.restrict (C.voidDiff m)))) :
    -- Conclusion (i): semitransparent solid void ceiling (explicit void-safe LTE trial constructed in proof)
    (∀ θt : H1Field Bdry, S.IsH1bc θt →
      (∀ x ∈ Vunion, θt.grad x = 0) →
      Integrable (fun x => matQuad (S.kc x) (θt.grad x)) (volume.restrict Ωsolid) →
      Integrable (fun x => S.kR x * ‖θt.grad x‖ ^ 2) (volume.restrict Ωsolid) →
      (∀ ν, Integrable (fun x => (4 * Real.pi / (3 * S.βtr ν x)) * ‖θt.grad x‖ ^ 2)
        (volume.restrict Ωsolid)) →
      (∀ ν x, x ∈ Ωsolid → Integrable (fun Ω : S2 => ((1 / S.βtr ν x) *
        S.CsqrtM ν x (fun ω => inner ℝ (ω : E3) (θt.grad x)) Ω) ^ 2) sphereSurf) →
      (∀ ν x Ω, Integrable (fun Ω' : S2 => S.Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * θt.val x) sphereSurf) →
      Integrable (fun ν => S.w ν * ∫ x in Ωsolid, (4 * Real.pi / (3 * S.βtr ν x)) * ‖θt.grad x‖ ^ 2) S.μF →
      (∫ ν, (S.w ν * ∫ x in Ωsolid, (4 * Real.pi / (3 * S.βtr ν x)) * ‖θt.grad x‖ ^ 2) ∂S.μF) =
        ∫ x in Ωsolid, S.kR x * ‖θt.grad x‖ ^ 2 →
      Glin ≤ ∫ x in Ωsolid, (matQuad (S.kc x) (θt.grad x) + S.kR x * ‖θt.grad x‖ ^ 2)) ∧
    -- Conclusion (ii): opaque-cavity primal minimum & T_0-uniform void ceiling
    (∀ (θt : H1Field Bdry) (c_m : Fin C.M → ℝ),
      C.IsH1bcSolid θt →
      (∀ m, ∀ b ∈ C.voidDiff m, θt.tr b = c_m m) →
      Gop ≤ ∫ x in C.Ωsolid, matQuad (C.kc x) (θt.grad x)) ∧
    -- Conclusion (iii): concrete 3D security-sphere ceiling & HS coated-sphere match
    (∀ (M : ℕ) (L volΩ ks ρmax : ℝ) (c : Fin M → E3) (r R : Fin M → ℝ) (keff : ℝ),
      0 < L → 0 < volΩ → 0 < ks →
      (∀ m, 0 < r m ∧ r m < R m) →
      (∀ m, (r m / R m) ^ 3 ≤ ρmax) → ρmax < 1 →
      (∑ m : Fin M, (4 * Real.pi / 3) * (R m) ^ 3 ≤ volΩ) →
      (keff ≤ (ks * L ^ 2 / volΩ) *
        ((volΩ - ∑ m : Fin M, (4 * Real.pi / 3) * (R m) ^ 3) * (1 / L ^ 2) +
          ∑ m : Fin M, ∫ x in {x : E3 | r m < ‖x - c m‖ ∧ ‖x - c m‖ < R m},
            ‖securityShellGrad L (r m) (R m) (c m) x‖ ^ 2)) →
      let φball := (1 / volΩ) * ∑ m : Fin M, (4 * Real.pi / 3) * (r m) ^ 3
      keff ≤ ks * (1 + (1 / volΩ) * ∑ m : Fin M,
          3 * ((4 * Real.pi / 3) * (r m) ^ 3) / (1 - (r m / R m) ^ 3)) ∧
      ks * (1 + (1 / volΩ) * ∑ m : Fin M,
          3 * ((4 * Real.pi / 3) * (r m) ^ 3) / (1 - (r m / R m) ^ 3)) ≤
        ks * (1 + 3 * φball / (1 - ρmax)) ∧
      (∀ φ : ℝ, φ < 1 → ks * (1 + 3 * φ / (1 - φ)) = kHSCoatedVoid ks φ)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part (i): Semitransparent solid with voids
    intro θt hθt hgrad_zero hkc_solid hkR_solid hv_solid hang_solid hscat_ang hfreq_solid hfubini
    letI := Classical.decPred (· ∈ Ωsolid)
    let vt : Freq → E3 → S2 → ℝ := fun ν x Ω =>
      if x ∈ Ωsolid then (1 / S.βtr ν x) * S.CsqrtM ν x (fun ω => inner ℝ (ω : E3) (θt.grad x)) Ω else 0
    have hv_eq_solid : ∀ ν, ∀ x ∈ Ωsolid,
        (∫ Ω : S2, (vt ν x Ω) ^ 2 ∂sphereSurf) = (4 * Real.pi / (3 * S.βtr ν x)) * ‖θt.grad x‖ ^ 2 := by
      intro ν x hx
      have h1 : (fun Ω : S2 => (vt ν x Ω) ^ 2) =
          fun Ω => ((1 / S.βtr ν x) * S.CsqrtM ν x (fun ω => inner ℝ (ω : E3) (θt.grad x)) Ω) ^ 2 := by
        funext Ω; simp [vt, hx]
      rw [h1]
      exact (dipole_csqrtM_energy_2b S ν x (θt.grad x) (hβtr_solid_pos ν x hx)).2.2
    have hv_eq_void : ∀ ν, ∀ x ∈ Vunion, (∫ Ω : S2, (vt ν x Ω) ^ 2 ∂sphereSurf) = 0 := by
      intro ν x hx
      have hnot : x ∉ Ωsolid := Disjoint.notMem_of_mem_right hΩ_disj hx
      simp [vt, hnot]
    have hv_int_solid : ∀ ν, Integrable (fun x => ∫ Ω : S2, (vt ν x Ω) ^ 2 ∂sphereSurf) (volume.restrict Ωsolid) :=
      fun ν => (hv_solid ν).congr (ae_restrict_of_forall_mem hΩs_meas (fun x hx => (hv_eq_solid ν x hx).symm))
    have hv_int_void : ∀ ν, Integrable (fun x => ∫ Ω : S2, (vt ν x Ω) ^ 2 ∂sphereSurf) (volume.restrict Vunion) :=
      fun ν => (integrable_zero _ _ _).congr (ae_restrict_of_forall_mem hV_meas (fun x hx => (hv_eq_void ν x hx).symm))
    have hv_int_all : ∀ ν, Integrable (fun x => ∫ Ω : S2, (vt ν x Ω) ^ 2 ∂sphereSurf) (volume.restrict S.Ω) := by
      intro ν; rw [hΩ_split]; exact IntegrableOn.union (hv_int_solid ν) (hv_int_void ν)
    have hv_int_val : ∀ ν, (∫ x in S.Ω, ∫ Ω : S2, (vt ν x Ω) ^ 2 ∂sphereSurf) =
        ∫ x in Ωsolid, (4 * Real.pi / (3 * S.βtr ν x)) * ‖θt.grad x‖ ^ 2 := by
      intro ν
      rw [hΩ_split, setIntegral_union hΩ_disj hV_meas (hv_int_solid ν) (hv_int_void ν),
        setIntegral_congr_fun hΩs_meas (fun x hx => hv_eq_solid ν x hx),
        setIntegral_congr_fun hV_meas (g := fun _ => (0 : ℝ)) (fun x hx => hv_eq_void ν x hx),
        integral_zero, add_zero]
    have hBwall0 : ∀ ν, S.Bwall ν θt.toWField = 0 := by
      intro ν
      have hmD : MeasurableSet S.ΓD := S.measurableSet_ΓH.union S.measurableSet_ΓC
      have h1 : (∫ b in S.ΓD, 2 * Real.pi * (S.εw ν b / (2 - S.εw ν b)) *
          (lambertAvg (S.normal b) (θt.toWField.tr b) - S.θw b) ^ 2 ∂S.μB) = 0 := by
        rw [setIntegral_congr_fun hmD (g := fun _ => (0 : ℝ)) (fun b hb => by simp [H1Field.toWField, lambertAvg_const, S.H1bc_tr θt hθt b hb]),
          integral_zero]
      have h2 : (∫ b in S.ΓD ∪ S.Γ0diff, 2 * ∫ Ω in hemiPlus (S.normal b),
          inner ℝ (Ω : E3) (S.normal b : E3) * (lambertFluct (S.normal b) (θt.toWField.tr b) Ω) ^ 2 ∂sphereSurf ∂S.μB) = 0 := by
        simp [lambertFluct, H1Field.toWField, lambertAvg_const]
      unfold CoupledLinearSystem.Bwall
      rw [h1, h2, add_zero]
    have hErad_eq : ∀ ν, S.EradFreq θt θt.toWField (vt ν) ν =
        ∫ x in Ωsolid, (4 * Real.pi / (3 * S.βtr ν x)) * ‖θt.grad x‖ ^ 2 := by
      intro ν
      rw [CoupledLinearSystem.EradFreq, hBwall0 ν, hv_int_val ν]
      simp only [H1Field.toWField, CoupledLinearSystem.Pscat, S.Pscat_const, sub_self, mul_zero,
        zero_pow (by norm_num : (2 : ℕ) ≠ 0), integral_zero, add_zero]
    have hadm : S.PrimalAdmissible θt (fun _ => θt.toWField) vt := {
      hθ := hθt
      hu := fun _ => S.IsW_liftH1 θt (Or.inl hθt)
      heven := fun _ _ _ => rfl
      heven_tr := fun _ _ _ => rfl
      hodd_stream := fun _ x Ω => by
        change inner ℝ (-(Ω : E3)) (θt.grad x) = -inner ℝ (Ω : E3) (θt.grad x); rw [inner_neg_left]
      hspec := fun _ _ _ _ => rfl
      hv_odd := fun ν x Ω => by
        dsimp only [vt]
        split_ifs
        · rw [S.CsqrtM_odd ν x _ (isL2S2_dipole (θt.grad x)) (fun ω => by
            change inner ℝ (-(ω : E3)) (θt.grad x) = -inner ℝ (ω : E3) (θt.grad x); rw [inner_neg_left]) Ω]; ring
        · simp
      hv_void := fun ν x _ Ω hβ0 => by
        dsimp only [vt]
        split_ifs
        · rw [S.CsqrtM_zero_void ν x _ Ω hβ0, mul_zero]
        · rfl
      hsqrt := fun ν x hx Ω => by
        rw [hΩ_split] at hx
        rcases hx with hxs | hxv
        · have hf : vt ν x = fun ω => (1 / S.βtr ν x) * S.CsqrtM ν x (fun ω' => inner ℝ (ω' : E3) (θt.grad x)) ω := by
            funext ω; simp [vt, hxs]
          rw [hf]
          exact (dipole_csqrtM_energy_2b S ν x (θt.grad x) (hβtr_solid_pos ν x hxs)).2.1 Ω
        · have hβ0 : S.β ν x = 0 := hvoid ν x hxv
          rw [S.CsqrtM_zero_void ν x _ Ω hβ0]
          simp [H1Field.toWField, hgrad_zero x hxv]
      hint_cond := S.H1bc_int θt hθt
      hint_freq := hfreq_solid.congr (ae_of_all _ fun ν => by dsimp only; rw [hErad_eq ν])
      hint_v := hv_int_all
      hint_scat := fun ν => by
        simp only [H1Field.toWField, CoupledLinearSystem.Pscat, S.Pscat_const, sub_self, mul_zero, integral_zero]
        exact integrable_zero _ _ _
      hint_abs := fun ν => by
        simp only [H1Field.toWField, sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0), integral_zero, mul_zero]
        exact integrable_zero _ _ _
      hint_ang := fun ν x => by
        let : IsFiniteMeasure sphereSurf := sphere_finite_thm2b
        refine ⟨?_, by simp [H1Field.toWField, integrable_const]⟩
        dsimp only [vt]
        split_ifs with hxs
        · exact hang_solid ν x hxs
        · simp [integrable_zero]
      hL2_u := fun _ x => isL2S2_const (θt.val x)
      hL2_v := fun ν x => by
        dsimp only [vt]
        split_ifs
        · exact isL2S2_smul (1 / S.βtr ν x) (S.CsqrtM_L2 ν x _ (isL2S2_dipole (θt.grad x)))
        · exact isL2S2_const 0
      hint_scat_ang := fun ν x => by
        refine ⟨?_, fun Ω => hscat_ang ν x Ω⟩
        simp only [H1Field.toWField, CoupledLinearSystem.Pscat, S.Pscat_const, sub_self, mul_zero]
        exact integrable_zero _ _ _
      hint_hemi := fun ν b _ => by
        let : IsFiniteMeasure sphereSurf := sphere_finite_thm2b
        have hc : Continuous (fun Ω : S2 => inner ℝ (Ω : E3) (S.normal b : E3) * θt.tr b) :=
          (continuous_subtypeVal.inner continuous_const).mul continuous_const
        have hi : Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (S.normal b : E3) * θt.tr b) sphereSurf := by
          refine Integrable.of_bound hc.aestronglyMeasurable |θt.tr b| (ae_of_all _ fun Ω => ?_)
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          have h1 : |inner ℝ (Ω : E3) (S.normal b : E3)| ≤ 1 := by
            rw [← Real.norm_eq_abs]
            calc ‖inner ℝ (Ω : E3) (S.normal b : E3)‖ ≤ ‖(Ω : E3)‖ * ‖(S.normal b : E3)‖ := norm_inner_le_norm _ _
              _ = 1 := by rw [mem_sphere_zero_iff_norm.mp Ω.2, mem_sphere_zero_iff_norm.mp (S.normal b).2, one_mul]
          nlinarith [abs_nonneg (θt.tr b)]
        refine ⟨hi.restrict, ?_⟩
        simp only [H1Field.toWField, lambertFluct, lambertAvg_const, sub_self,
          zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero]
        exact integrable_zero _ _ _
      hint_wall := fun ν => by
        have hmD : MeasurableSet S.ΓD := S.measurableSet_ΓH.union S.measurableSet_ΓC
        refine ⟨?_, ?_⟩
        · refine (integrable_zero _ _ _).congr (ae_restrict_of_forall_mem hmD fun b hb => ?_)
          simp [H1Field.toWField, lambertAvg_const, S.H1bc_tr θt hθt b hb]
        · simp only [H1Field.toWField, lambertFluct, lambertAvg_const, sub_self,
            zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, integral_zero]
          exact integrable_zero _ _ _
    }
    have hEcond_eq : S.Econd θt = ∫ x in Ωsolid, matQuad (S.kc x) (θt.grad x) := by
      unfold CoupledLinearSystem.Econd
      have hkc_void : Integrable (fun x => matQuad (S.kc x) (θt.grad x)) (volume.restrict Vunion) := by
        refine (integrable_zero _ _ _).congr (ae_restrict_of_forall_mem hV_meas fun x hx => ?_)
        simp [matQuad, matBilin, hgrad_zero x hx]
      rw [hΩ_split, setIntegral_union hΩ_disj hV_meas hkc_solid hkc_void,
        setIntegral_congr_fun hV_meas (g := fun _ => (0 : ℝ)) (fun x hx => by simp [matQuad, matBilin, hgrad_zero x hx]),
        integral_zero, add_zero]
    have hEradCoup_eq : S.EradCoup θt (fun _ => θt.toWField) vt =
        ∫ x in Ωsolid, S.kR x * ‖θt.grad x‖ ^ 2 := by
      unfold CoupledLinearSystem.EradCoup
      simp_rw [hErad_eq]
      exact hfubini
    calc Glin ≤ S.JP θt (fun _ => θt.toWField) vt := hprimal_lin θt _ vt hadm
      _ = (∫ x in Ωsolid, matQuad (S.kc x) (θt.grad x)) + ∫ x in Ωsolid, S.kR x * ‖θt.grad x‖ ^ 2 := by
        rw [CoupledLinearSystem.JP, hEcond_eq, hEradCoup_eq]
      _ = ∫ x in Ωsolid, (matQuad (S.kc x) (θt.grad x) + S.kR x * ‖θt.grad x‖ ^ 2) :=
        (integral_add hkc_solid hkR_solid).symm
  · -- Part (ii): Opaque solid with transparent cavities
    intro θt c_m hθt htr
    obtain ⟨hInt_t, hInt_op, hInt_bilin, hInt_diff, hInt_bop, hInt_bt, hInt_fop, hInt_ft, hInt_eo⟩ := hcav_int θt hθt
    let η : H1Field Bdry := H1Field.sub θt θop
    have hη : C.IsH10Solid η := C.H1bc_sub θt θop hθt hθop
    have hquad_id : (∫ x in C.Ωsolid, matQuad (C.kc x) (θt.grad x)) =
        (∫ x in C.Ωsolid, matQuad (C.kc x) (θop.grad x)) +
        2 * (∫ x in C.Ωsolid, matBilin (C.kc x) (η.grad x) (θop.grad x)) +
        (∫ x in C.Ωsolid, matQuad (C.kc x) (η.grad x)) := by
      have hpt : (fun x => matQuad (C.kc x) (θt.grad x)) =
          fun x => matQuad (C.kc x) (θop.grad x) + 2 * matBilin (C.kc x) (η.grad x) (θop.grad x) +
            matQuad (C.kc x) (η.grad x) := by
        funext x
        have hadd : θt.grad x = η.grad x + θop.grad x := by
          simp [η, H1Field.sub]
        rw [hadd, matQuad_add_symm (C.kc x) (C.kc_symm x) (η.grad x) (θop.grad x)]
        ring
      have hInt_bilin' : Integrable (fun x => matBilin (C.kc x) (η.grad x) (θop.grad x)) (volume.restrict C.Ωsolid) := hInt_bilin
      have hInt_diff' : Integrable (fun x => matQuad (C.kc x) (η.grad x)) (volume.restrict C.Ωsolid) := hInt_diff
      have hInt_12 : Integrable (fun x => matQuad (C.kc x) (θop.grad x) + 2 * matBilin (C.kc x) (η.grad x) (θop.grad x)) (volume.restrict C.Ωsolid) :=
        hInt_op.add (hInt_bilin'.const_mul 2)
      rw [hpt, integral_add hInt_12 hInt_diff',
        integral_add hInt_op (hInt_bilin'.const_mul 2), integral_const_mul]
    have hweak := hcav_weak_flux η hη
    have hflux_const : ∀ m ν,
        (∫ b in C.voidDiff m, (θt.tr b * ∫ Ω : S2, inner ℝ (Ω : E3) (C.normal m b : E3) *
          oddAng (uOp m ν b) Ω ∂sphereSurf) ∂C.μB) = 0 := by
      intro m ν
      have h0 := hcav_green_zero m ν (fun _ _ => c_m m) (fun _ _ => rfl) (Or.inl ⟨c_m m, fun _ _ => rfl⟩)
      have heq : (∫ b in C.voidDiff m, (θt.tr b * ∫ Ω : S2, inner ℝ (Ω : E3) (C.normal m b : E3) *
          oddAng (uOp m ν b) Ω ∂sphereSurf) ∂C.μB) =
          ∫ b in C.voidDiff m, (∫ Ω : S2, inner ℝ (Ω : E3) (C.normal m b : E3) *
            c_m m * oddAng (uOp m ν b) Ω ∂sphereSurf) ∂C.μB := by
        refine setIntegral_congr_fun (C.measurableSet_voidDiff m) fun b hb => ?_
        rw [htr m b hb, ← integral_const_mul]
        congr 1; funext Ω; ring
      rw [heq, h0]
    have hflux_η : ∀ m,
        (∫ ν, (C.w ν * ∫ b in C.voidDiff m, (η.tr b * ∫ Ω : S2, inner ℝ (Ω : E3) (C.normal m b : E3) *
          oddAng (uOp m ν b) Ω ∂sphereSurf) ∂C.μB) ∂C.μF) =
        -(∫ ν, (C.w ν * ∫ b in C.voidDiff m, (θop.tr b * ∫ Ω : S2, inner ℝ (Ω : E3) (C.normal m b : E3) *
          oddAng (uOp m ν b) Ω ∂sphereSurf) ∂C.μB) ∂C.μF) := by
      intro m
      have hinner : ∀ ν,
          (∫ b in C.voidDiff m, (η.tr b * ∫ Ω : S2, inner ℝ (Ω : E3) (C.normal m b : E3) *
            oddAng (uOp m ν b) Ω ∂sphereSurf) ∂C.μB) =
          -(∫ b in C.voidDiff m, (θop.tr b * ∫ Ω : S2, inner ℝ (Ω : E3) (C.normal m b : E3) *
            oddAng (uOp m ν b) Ω ∂sphereSurf) ∂C.μB) := by
        intro ν
        have hsub : (fun b => η.tr b * ∫ Ω : S2, inner ℝ (Ω : E3) (C.normal m b : E3) *
            oddAng (uOp m ν b) Ω ∂sphereSurf) =
            fun b => θt.tr b * (∫ Ω : S2, inner ℝ (Ω : E3) (C.normal m b : E3) *
              oddAng (uOp m ν b) Ω ∂sphereSurf) -
              θop.tr b * (∫ Ω : S2, inner ℝ (Ω : E3) (C.normal m b : E3) *
                oddAng (uOp m ν b) Ω ∂sphereSurf) := by
          funext b; simp [η, H1Field.sub, sub_mul]
        rw [hsub, integral_sub (hInt_bt m ν) (hInt_bop m ν), hflux_const m ν, zero_sub]
      simp_rw [hinner, mul_neg, integral_neg]
    have hwall_nonneg : ∀ m ν,
        0 ≤ -(∫ b in C.voidDiff m, (θop.tr b * ∫ Ω : S2, inner ℝ (Ω : E3) (C.normal m b : E3) *
          oddAng (uOp m ν b) Ω ∂sphereSurf) ∂C.μB) := by
      intro m ν
      have hgreen := hcav_green_zero m ν (fun b => evenAng (uOp m ν b))
        (fun b Ω => by
          have hnn : negS2 (negS2 Ω) = Ω := Subtype.ext (neg_neg (Ω : E3))
          unfold evenAng; rw [hnn]; ring)
        (Or.inr (fun _ _ => rfl))
      have hcomb : -(∫ b in C.voidDiff m, (θop.tr b * ∫ Ω : S2, inner ℝ (Ω : E3) (C.normal m b : E3) *
          oddAng (uOp m ν b) Ω ∂sphereSurf) ∂C.μB) =
          ∫ b in C.voidDiff m, (∫ Ω : S2, inner ℝ (Ω : E3) (C.normal m b : E3) *
            (evenAng (uOp m ν b) Ω - θop.tr b) * oddAng (uOp m ν b) Ω ∂sphereSurf) ∂C.μB := by
        rw [← zero_sub, ← hgreen, ← integral_sub (hInt_eo m ν) (hInt_bop m ν)]
        refine setIntegral_congr_fun (C.measurableSet_voidDiff m) fun b hb => ?_
        obtain ⟨_, _, hi_eo, hi_o⟩ := hcav_ang_int m ν b hb
        rw [← integral_const_mul, ← integral_sub hi_eo (hi_o.const_mul (θop.tr b))]
        congr 1; funext Ω; ring
      rw [hcomb]
      refine setIntegral_nonneg (C.measurableSet_voidDiff m) fun b hb => ?_
      obtain ⟨hu_p, hu_m, hi_eo, hi_o⟩ := hcav_ang_int m ν b hb
      have hneg_neg : ∀ Ω : S2, negS2 (negS2 Ω) = Ω := fun Ω => by apply Subtype.ext; exact neg_neg _
      have heven_f : ∀ Ω : S2, evenAng (uOp m ν b) (negS2 Ω) - θop.tr b = evenAng (uOp m ν b) Ω - θop.tr b := by
        intro Ω; unfold evenAng; rw [hneg_neg]; ring
      have hodd_g : ∀ Ω : S2, oddAng (uOp m ν b) (negS2 Ω) = -oddAng (uOp m ν b) Ω := by
        intro Ω; unfold oddAng; rw [hneg_neg]; ring
      have hi_prod : Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (C.normal m b : E3) *
          (evenAng (uOp m ν b) Ω - θop.tr b) * oddAng (uOp m ν b) Ω) sphereSurf := by
        have heq : (fun Ω : S2 => inner ℝ (Ω : E3) (C.normal m b : E3) *
            (evenAng (uOp m ν b) Ω - θop.tr b) * oddAng (uOp m ν b) Ω) =
            fun Ω : S2 => inner ℝ (Ω : E3) (C.normal m b : E3) * evenAng (uOp m ν b) Ω * oddAng (uOp m ν b) Ω -
              θop.tr b * (inner ℝ (Ω : E3) (C.normal m b : E3) * oddAng (uOp m ν b) Ω) := by
          funext Ω; ring
        rw [heq]; exact hi_eo.sub (hi_o.const_mul _)
      rw [integral_sphere_even_odd (C.normal m b) heven_f hodd_g hi_prod]
      have hi_even_h : Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (C.normal m b : E3) *
          (evenAng (uOp m ν b) Ω - θop.tr b)) (sphereSurf.restrict (hemiPlus (C.normal m b))) := by
        let : IsFiniteMeasure sphereSurf := sphere_finite_thm2b
        have hw_int : Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (C.normal m b : E3))
            (sphereSurf.restrict (hemiPlus (C.normal m b))) := by
          have hc : Continuous (fun Ω : S2 => inner ℝ (Ω : E3) (C.normal m b : E3)) :=
            continuous_subtypeVal.inner continuous_const
          refine (Integrable.of_bound hc.aestronglyMeasurable 1 (ae_of_all _ fun Ω => ?_)).restrict
          calc ‖inner ℝ (Ω : E3) (C.normal m b : E3)‖ ≤ ‖(Ω : E3)‖ * ‖(C.normal m b : E3)‖ := norm_inner_le_norm _ _
            _ = 1 := by rw [mem_sphere_zero_iff_norm.mp Ω.2, mem_sphere_zero_iff_norm.mp (C.normal m b).2, one_mul]
        have heq : (fun Ω : S2 => inner ℝ (Ω : E3) (C.normal m b : E3) * (evenAng (uOp m ν b) Ω - θop.tr b)) =
            fun Ω : S2 => (1 / 2 : ℝ) * (inner ℝ (Ω : E3) (C.normal m b : E3) * uOp m ν b Ω +
              inner ℝ (Ω : E3) (C.normal m b : E3) * uOp m ν b (negS2 Ω)) -
              θop.tr b * inner ℝ (Ω : E3) (C.normal m b : E3) := by
          funext Ω; unfold evenAng; ring
        rw [heq]; exact ((hu_p.add hu_m).const_mul (1 / 2 : ℝ)).sub (hw_int.const_mul _)
      have hi_odd_h : Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (C.normal m b : E3) *
          oddAng (uOp m ν b) Ω) (sphereSurf.restrict (hemiPlus (C.normal m b))) := hi_o.restrict
      rw [integral_hemiPlus_orthog (C.normal m b) hi_even_h hi_odd_h hi_prod.restrict]
      have hpar := diffuse_boundary_parity (C.normal m b) (C.εm_mem m ν b) hu_p hu_m (hcav_diffuse m ν b hb)
      have havg_sub : lambertAvg (C.normal m b) (fun Ω => evenAng (uOp m ν b) Ω - θop.tr b) =
          lambertAvg (C.normal m b) (evenAng (uOp m ν b)) - θop.tr b := by
        let : IsFiniteMeasure sphereSurf := sphere_finite_thm2b
        have hw_int : Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (C.normal m b : E3))
            (sphereSurf.restrict (hemiPlus (C.normal m b))) := by
          have hc : Continuous (fun Ω : S2 => inner ℝ (Ω : E3) (C.normal m b : E3)) :=
            continuous_subtypeVal.inner continuous_const
          refine (Integrable.of_bound hc.aestronglyMeasurable 1 (ae_of_all _ fun Ω => ?_)).restrict
          calc ‖inner ℝ (Ω : E3) (C.normal m b : E3)‖ ≤ ‖(Ω : E3)‖ * ‖(C.normal m b : E3)‖ := norm_inner_le_norm _ _
            _ = 1 := by rw [mem_sphere_zero_iff_norm.mp Ω.2, mem_sphere_zero_iff_norm.mp (C.normal m b).2, one_mul]
        have hi_ep : Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (C.normal m b : E3) * evenAng (uOp m ν b) Ω)
            (sphereSurf.restrict (hemiPlus (C.normal m b))) := by
          have heq : (fun Ω : S2 => inner ℝ (Ω : E3) (C.normal m b : E3) * evenAng (uOp m ν b) Ω) =
              fun Ω : S2 => (1 / 2 : ℝ) * (inner ℝ (Ω : E3) (C.normal m b : E3) * uOp m ν b Ω +
                inner ℝ (Ω : E3) (C.normal m b : E3) * uOp m ν b (negS2 Ω)) := by
            funext Ω; unfold evenAng; ring
          rw [heq]; exact (hu_p.add hu_m).const_mul _
        unfold lambertAvg
        have heq : (fun Ω : S2 => inner ℝ (Ω : E3) (C.normal m b : E3) * (evenAng (uOp m ν b) Ω - θop.tr b)) =
            fun Ω : S2 => inner ℝ (Ω : E3) (C.normal m b : E3) * evenAng (uOp m ν b) Ω -
              inner ℝ (Ω : E3) (C.normal m b : E3) * θop.tr b := by
          funext Ω; ring
        rw [heq, integral_sub hi_ep (hw_int.mul_const _), integral_mul_const, integral_hemiPlus_inner]
        field_simp [Real.pi_ne_zero]
      have hfluct_sub : ∀ Ω ∈ hemiPlus (C.normal m b),
          lambertFluct (C.normal m b) (fun ω => evenAng (uOp m ν b) ω - θop.tr b) Ω =
          lambertFluct (C.normal m b) (evenAng (uOp m ν b)) Ω := by
        intro Ω _; unfold lambertFluct; rw [havg_sub]; ring
      have hterm1 : 0 ≤ Real.pi * lambertAvg (C.normal m b) (fun Ω => evenAng (uOp m ν b) Ω - θop.tr b) *
          lambertAvg (C.normal m b) (oddAng (uOp m ν b)) := by
        rw [havg_sub]
        have hε := C.εm_mem m ν b
        have h2e : 0 < 2 - C.εm m ν b := by linarith [hε.2]
        have hodd_eq : lambertAvg (C.normal m b) (oddAng (uOp m ν b)) =
            (C.εm m ν b / (2 - C.εm m ν b)) * (lambertAvg (C.normal m b) (evenAng (uOp m ν b)) - θop.tr b) := by
          rw [div_mul_eq_mul_div, eq_div_iff h2e.ne']
          linarith [hpar.1]
        rw [hodd_eq]
        have hdiv : 0 ≤ C.εm m ν b / (2 - C.εm m ν b) := div_nonneg hε.1 h2e.le
        have hmul : Real.pi * (lambertAvg (C.normal m b) (evenAng (uOp m ν b)) - θop.tr b) *
            (C.εm m ν b / (2 - C.εm m ν b) * (lambertAvg (C.normal m b) (evenAng (uOp m ν b)) - θop.tr b)) =
            Real.pi * (C.εm m ν b / (2 - C.εm m ν b)) *
              (lambertAvg (C.normal m b) (evenAng (uOp m ν b)) - θop.tr b) ^ 2 := by ring
        rw [hmul]
        exact mul_nonneg (mul_nonneg Real.pi_pos.le hdiv) (sq_nonneg _)
      have hterm2 : 0 ≤ ∫ Ω in hemiPlus (C.normal m b), inner ℝ (Ω : E3) (C.normal m b : E3) *
          lambertFluct (C.normal m b) (fun ω => evenAng (uOp m ν b) ω - θop.tr b) Ω *
          lambertFluct (C.normal m b) (oddAng (uOp m ν b)) Ω ∂sphereSurf := by
        have hmeas : MeasurableSet (hemiPlus (C.normal m b)) :=
          (isOpen_lt continuous_const (continuous_subtypeVal.inner continuous_const)).measurableSet
        refine setIntegral_nonneg hmeas fun Ω hΩ => ?_
        rw [hfluct_sub Ω hΩ, hpar.2 Ω hΩ]
        have hsq : inner ℝ (Ω : E3) (C.normal m b : E3) *
            lambertFluct (C.normal m b) (evenAng (uOp m ν b)) Ω *
            lambertFluct (C.normal m b) (evenAng (uOp m ν b)) Ω =
            inner ℝ (Ω : E3) (C.normal m b : E3) *
              (lambertFluct (C.normal m b) (evenAng (uOp m ν b)) Ω) ^ 2 := by ring
        rw [hsq]
        exact mul_nonneg (le_of_lt hΩ) (sq_nonneg _)
      linarith
    have hsum_nonneg : 0 ≤ -(∑ m : Fin C.M, ∫ ν, (C.w ν * ∫ b in C.voidDiff m,
        (θop.tr b * ∫ Ω : S2, inner ℝ (Ω : E3) (C.normal m b : E3) *
          oddAng (uOp m ν b) Ω ∂sphereSurf) ∂C.μB) ∂C.μF) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_nonneg fun m _ => ?_
      rw [← integral_neg]
      refine integral_nonneg fun ν => ?_
      rw [← mul_neg]
      exact mul_nonneg (C.w_pos ν).le (hwall_nonneg m ν)
    have hbilin_val : (∫ x in C.Ωsolid, matBilin (C.kc x) (η.grad x) (θop.grad x)) =
        -(∑ m : Fin C.M, ∫ ν, (C.w ν * ∫ b in C.voidDiff m,
          (θop.tr b * ∫ Ω : S2, inner ℝ (Ω : E3) (C.normal m b : E3) *
            oddAng (uOp m ν b) Ω ∂sphereSurf) ∂C.μB) ∂C.μF) := by
      have h1 : (∫ x in C.Ωsolid, matBilin (C.kc x) (η.grad x) (θop.grad x)) =
          ∑ m : Fin C.M, ∫ ν, (C.w ν * ∫ b in C.voidDiff m,
            (η.tr b * ∫ Ω : S2, inner ℝ (Ω : E3) (C.normal m b : E3) *
              oddAng (uOp m ν b) Ω ∂sphereSurf) ∂C.μB) ∂C.μF := sub_eq_zero.mp hweak
      rw [h1]
      simp_rw [hflux_η]
      rw [Finset.sum_neg_distrib]
    have hdiff_nonneg : 0 ≤ ∫ x in C.Ωsolid, matQuad (C.kc x) (η.grad x) :=
      integral_nonneg fun x => le_trans (mul_nonneg C.kmin_pos.le (sq_nonneg _)) (C.kc_pos x (η.grad x))
    linarith [hquad_id, hGop_flux, hbilin_val, hsum_nonneg, hdiff_nonneg]
  · -- Part (iii): Concrete 3D security-sphere ceiling & HS coated-sphere match
    intro M L volΩ ks ρmax c r R keff hL hvol hks hrR hρmax hρmax1 hsumR hkeff φball
    have hshell : ∀ m : Fin M,
        (∫ x in {x : E3 | r m < ‖x - c m‖ ∧ ‖x - c m‖ < R m},
          ‖securityShellGrad L (r m) (R m) (c m) x‖ ^ 2) =
        (1 / L ^ 2) * ((4 * Real.pi / 3) * (R m) ^ 3 +
          3 * ((4 * Real.pi / 3) * (r m) ^ 3) / (1 - (r m / R m) ^ 3)) :=
      fun m => security_sphere_shell_energy (c m) hL (hrR m).1 (hrR m).2
    have hbound1 : keff ≤ ks * (1 + (1 / volΩ) * ∑ m : Fin M,
        3 * ((4 * Real.pi / 3) * (r m) ^ 3) / (1 - (r m / R m) ^ 3)) := by
      have hsum_eq : (∑ m : Fin M, ∫ x in {x : E3 | r m < ‖x - c m‖ ∧ ‖x - c m‖ < R m},
            ‖securityShellGrad L (r m) (R m) (c m) x‖ ^ 2) =
          (1 / L ^ 2) * ((∑ m : Fin M, (4 * Real.pi / 3) * (R m) ^ 3) +
            ∑ m : Fin M, 3 * ((4 * Real.pi / 3) * (r m) ^ 3) / (1 - (r m / R m) ^ 3)) := by
        rw [Finset.sum_congr rfl (fun m _ => hshell m), ← Finset.mul_sum, Finset.sum_add_distrib]
      rw [hsum_eq] at hkeff
      refine le_trans hkeff (le_of_eq ?_)
      field_simp [hL.ne', hvol.ne']
      ring
    have hbound2 : ks * (1 + (1 / volΩ) * ∑ m : Fin M,
          3 * ((4 * Real.pi / 3) * (r m) ^ 3) / (1 - (r m / R m) ^ 3)) ≤
        ks * (1 + 3 * φball / (1 - ρmax)) := by
      have h1ρ : 0 < 1 - ρmax := sub_pos.mpr hρmax1
      have hsum_le : (∑ m : Fin M, 3 * ((4 * Real.pi / 3) * (r m) ^ 3) / (1 - (r m / R m) ^ 3)) ≤
          ∑ m : Fin M, 3 * ((4 * Real.pi / 3) * (r m) ^ 3) / (1 - ρmax) := by
        refine Finset.sum_le_sum fun m _ => ?_
        have hrm : 0 < r m := (hrR m).1
        have hnum : 0 ≤ 3 * ((4 * Real.pi / 3) * (r m) ^ 3) := by positivity
        exact div_le_div_of_nonneg_left hnum h1ρ (sub_le_sub_left (hρmax m) 1)
      have hrhs : (1 / volΩ) * (∑ m : Fin M, 3 * ((4 * Real.pi / 3) * (r m) ^ 3) / (1 - ρmax)) =
          3 * φball / (1 - ρmax) := by
        rw [← Finset.sum_div, ← Finset.mul_sum]
        dsimp [φball]; ring
      nlinarith [mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ 1 / volΩ by positivity), hrhs]
    refine ⟨hbound1, hbound2, fun φ hφ => ?_⟩
    unfold kHSCoatedVoid
    have h1φ : 1 - φ ≠ 0 := (sub_pos.mpr hφ).ne'
    field_simp [h1φ]; ring

end RadiativeConductiveFiveLaws
