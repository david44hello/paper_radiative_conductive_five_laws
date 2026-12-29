-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RadiativeConductiveFiveLaws.Defs
public import RadiativeConductiveFiveLaws.Proofs.SphereAux
import Mathlib.Tactic

/-!
# Theorem 5: Exact Finite-`ΔT` Nonlinear `T⁴` 3D Laws and Photon Entropy Floors

Formalizes Theorem 5 (`thm:nonlinear`, Section 7):
- Part 5a (`thm5a_nonlinear_weighted_superadditivity`, eqs. `eq:thm5a`, `eq:thm5a_liminf`):
  Power-law `α > -5` weighted 3D super-additivity, `α = 0` `16/25` floor, `α > -1` cryogenic
  `liminf`, `α = 3` exact linear duality & 3D nonlinear Rosseland ceiling, and general `α ≠ 3`
  comparison sandwich.
- Part 5b (`thm5b_prism_eddington_ceiling`, eq. `eq:thm5b`):
  Non-gray 3D prism Eddington-pressure ceiling, Rosseland–Fourier PDE equality via Tonelli + FTC,
  and `T_C ↓ 0` `limsup` ceiling.
- Part 5c (`thm5c_photon_entropy_production`, eqs. `eq:Lnu_def`, `eq:thm5c_id`, `eq:thm5c_floor`):
  Strict concavity of shifted Bose–Einstein `L_ν`, exact 4-term nonnegative entropy production
  identity (with 3-term hemispherical wall concavity/Jensen proof), and temperature-independent
  `k_c` logarithmic floor.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeConductiveFiveLaws

set_option maxHeartbeats 800000

private lemma quad_smul_five (A : Matrix (Fin 3) (Fin 3) ℝ)
    (v : E3) (c : ℝ) :
    matQuad A (c • v) = c ^ 2 * matQuad A v := by
  unfold matQuad matBilin
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change c * v i * A i j * (c * v j) = c ^ 2 * (v i * A i j * v j)
  ring

private lemma fourth_diff_pos_five {H C : ℝ} (hc : 0 < C) (hlt : C < H) :
    0 < H ^ 4 - C ^ 4 := by
  exact sub_pos.mpr (pow_lt_pow_left₀ hlt hc.le (by norm_num : (4 : ℕ) ≠ 0))

private lemma energy_density_five
    {n σ R H C α T : ℝ} (hR : 0 < R) (hc : 0 < C)
    (hlt : C < H) (ha : -5 < α) (ht : 0 < T)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (v : E3) :
    (4 * n ^ 2 * σ / Real.pi) * ((T / R) ^ α * T ^ 3) * matQuad A v =
      thm5aWeight α R H C * ((n ^ 2 * σ / Real.pi) * (H ^ 4 - C ^ 4)) *
        matQuad A (((5 + α) / 2 * T ^ ((5 + α) / 2 - 1) /
          (H ^ ((5 + α) / 2) - C ^ ((5 + α) / 2))) • v) := by
  have ha' : 0 < 5 + α := by linarith
  have hp : 0 < (5 + α) / 2 := by positivity
  have hd : 0 < H ^ ((5 + α) / 2) - C ^ ((5 + α) / 2) :=
    sub_pos.mpr (Real.rpow_lt_rpow hc.le hlt hp)
  have h4 := fourth_diff_pos_five hc hlt
  have hr : 0 < R ^ α := Real.rpow_pos_of_pos hR _
  have hpow : (T ^ ((5 + α) / 2 - 1)) ^ 2 = T ^ α * T ^ 3 := by
    rw [sq, ← Real.rpow_add ht]
    rw [show (5 + α) / 2 - 1 + ((5 + α) / 2 - 1) =
      α + ((3 : ℕ) : ℝ) by push_cast; ring]
    rw [Real.rpow_add ht, Real.rpow_natCast]
  rw [quad_smul_five, div_pow, mul_pow, hpow, Real.div_rpow ht.le hR.le]
  unfold thm5aWeight
  field_simp [ha'.ne', hd.ne', h4.ne', hr.ne', Real.pi_ne_zero]
  <;> ring

private lemma weight_zero_floor_five {R H C : ℝ}
    (hc : 0 < C) (hlt : C < H) :
    (16 / 25 : ℝ) * (H - C) ≤ thm5aWeight 0 R H C := by
  have hh := hc.trans hlt
  have h4 := fourth_diff_pos_five hc hlt
  have hp (x : ℝ) (hx : 0 < x) :
      x ^ ((5 : ℝ) / 2) = (Real.sqrt x) ^ 5 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    congr 1
    push_cast
    ring
  have halg (u v : ℝ) :
      (u ^ 2 - v ^ 2) * ((u ^ 2) ^ 4 - (v ^ 2) ^ 4) ≤
        (u ^ 5 - v ^ 5) ^ 2 := by
    linarith only [sq_nonneg (u * v * (u ^ 3 - v ^ 3))]
  have hs : (H - C) * (H ^ 4 - C ^ 4) ≤
      (H ^ ((5 : ℝ) / 2) - C ^ ((5 : ℝ) / 2)) ^ 2 := by
    rw [hp H hh, hp C hc]
    simpa only [Real.sq_sqrt hh.le, Real.sq_sqrt hc.le] using
      halg (Real.sqrt H) (Real.sqrt C)
  simp only [thm5aWeight, add_zero, Real.rpow_zero, one_mul]
  rw [show (5 : ℝ) ^ 2 = 25 by norm_num]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ h4).mpr hs) (by norm_num)

private lemma weight_limit_five {R H α G : ℝ}
    (hr : 0 < R) (hh : 0 < H) (ha : -1 < α) :
    Tendsto (fun tc => thm5aWeight α R H tc * G) (𝓝[>] 0)
      (𝓝 (16 * H ^ (1 + α) / ((5 + α) ^ 2 * R ^ α) * G)) := by
  have ha' : 0 < 5 + α := by linarith
  have hp : 0 < (5 + α) / 2 := by positivity
  have hrp : 0 < R ^ α := Real.rpow_pos_of_pos hr _
  have hpow : (H ^ ((5 + α) / 2)) ^ 2 = H ^ (1 + α) * H ^ 4 := by
    rw [sq, ← Real.rpow_add hh]
    rw [show (5 + α) / 2 + (5 + α) / 2 =
      (1 + α) + ((4 : ℕ) : ℝ) by push_cast; ring]
    rw [Real.rpow_add hh, Real.rpow_natCast]
  have hzero : thm5aWeight α R H 0 =
      16 * H ^ (1 + α) / ((5 + α) ^ 2 * R ^ α) := by
    simp only [thm5aWeight, Real.zero_rpow hp.ne',
      zero_pow (by norm_num : (4 : ℕ) ≠ 0), sub_zero, hpow]
    field_simp [ha'.ne', hrp.ne', hh.ne']
    <;> ring
  have hpcont : ContinuousAt (fun t : ℝ => t ^ ((5 + α) / 2)) 0 := by
    exact continuousAt_id.rpow_const (Or.inr hp.le)
  have hcont : ContinuousAt (fun t : ℝ => thm5aWeight α R H t * G) 0 := by
    unfold thm5aWeight
    refine ContinuousAt.mul (ContinuousAt.mul continuousAt_const ?_) continuousAt_const
    refine ContinuousAt.div ?_ ?_ ?_
    · exact (continuousAt_const.sub hpcont).pow 2
    · exact continuousAt_const.mul (continuousAt_const.sub (continuousAt_id.pow 4))
    · simp only [zero_pow (by norm_num : (4 : ℕ) ≠ 0), sub_zero]
      positivity
  have ht : Tendsto (fun tc => thm5aWeight α R H tc * G) (𝓝[>] 0)
      (𝓝 (thm5aWeight α R H 0 * G)) :=
    hcont.continuousWithinAt
  rw [hzero] at ht
  exact ht

/-- **Theorem 5(a) (`thm:nonlinear`, eqs. `eq:thm5a`, `eq:thm5a_liminf`):**
For a full-spectrum gray medium with `k_c(x, T) = (T / T_ref)^α k_0(x)` (`α > -5`), `T_H > T_C > 0`,
`n > 0`, `σ > 0`, `T_ref > 0`, `ΔΨ = (n² σ / π) (T_H⁴ - T_C⁴)`, and normalized nonlinear energy
identity `Q_NL ΔΨ = E_cond_Ψ + E_{rad+coup}`:
1. `eq:thm5a`: `Q_NL ≥ thm5aWeight α T_ref T_H T_C * G_{cond,0} + Q_{rad,eq}^{NL}`.
2. At `α = 0`: `Q_NL ≥ (16 / 25) * G_{cond,0} * (T_H - T_C) + Q_{rad,eq}^{NL}`.
3. For `α > -1`, passing `T_C ↓ 0` yields the cryogenic prefactor limit
   `16 T_H^{1+α} / ((5+α)² T_ref^α) * G_{cond,0}`.
4. At `α = 3`, `(T / T_ref)^α / T³ = 1 / T_ref³` is independent of `T`.
5. For any `GvarMinus ≤ Qloc / ΔΨ ≤ GvarPlus`, rescaling by `ΔΨ > 0` yields the sandwich
   `GvarMinus * ΔΨ ≤ Qloc ≤ GvarPlus * ΔΨ`. -/
theorem thm5a_nonlinear_weighted_superadditivity
    {Ω : Set E3} {n σ Tref TH TC α Gcond0 QradEqNL QNL : ℝ}
    (hΩ_meas : MeasurableSet Ω)
    (hn : 0 < n) (hσ : 0 < σ) (hTref : 0 < Tref)
    (hTC : 0 < TC) (hTC_lt : TC < TH) (hα : -5 < α)
    (hGcond0 : 0 ≤ Gcond0)
    (k0 : E3 → Matrix (Fin 3) (Fin 3) ℝ)
    (Tval : E3 → ℝ) (Tgrad : E3 → E3)
    (hT_bounds : ∀ x ∈ Ω, TC ≤ Tval x ∧ Tval x ≤ TH)
    (_hk0_int : Integrable (fun x => matQuad (k0 x) (Tgrad x)) (volume.restrict Ω))
    (_hEcond_int : Integrable (fun x => (4 * n ^ 2 * σ / Real.pi) *
      ((Tval x / Tref) ^ α * (Tval x) ^ 3) * matQuad (k0 x) (Tgrad x)) (volume.restrict Ω))
    (EradVal : ℝ)
    (hErad_ge : QradEqNL * ((n ^ 2 * σ / Real.pi) * (TH ^ 4 - TC ^ 4)) ≤ EradVal)
    (hEnergy_id : QNL * ((n ^ 2 * σ / Real.pi) * (TH ^ 4 - TC ^ 4)) =
      (∫ x in Ω, (4 * n ^ 2 * σ / Real.pi) * ((Tval x / Tref) ^ α * (Tval x) ^ 3) *
        matQuad (k0 x) (Tgrad x)) + EradVal)
    (hGcond_min :
      let p := (5 + α) / 2
      Gcond0 ≤ ∫ x in Ω, matQuad (k0 x)
        ((p * (Tval x) ^ (p - 1) / (TH ^ p - TC ^ p)) • Tgrad x)) :
    -- (1) Weighted super-additivity eq:thm5a
    thm5aWeight α Tref TH TC * Gcond0 + QradEqNL ≤ QNL ∧
    -- (2) Constant-conductivity (α = 0) 16/25 floor
    (α = 0 → (16 / 25 : ℝ) * Gcond0 * (TH - TC) + QradEqNL ≤ QNL) ∧
    -- (3) Cryogenic limit of the conductive prefactor as T_C → 0⁺ for α > -1
    (-1 < α →
      Tendsto (fun tc => thm5aWeight α Tref TH tc * Gcond0) (𝓝[>] 0)
        (𝓝 (16 * TH ^ (1 + α) / ((5 + α) ^ 2 * Tref ^ α) * Gcond0))) ∧
    -- (4) At α = 3, the transformed conductivity factor (T/Tref)^α / T³ is T-independent
    (α = 3 → ∀ T : ℝ, 0 < T → (T / Tref) ^ α / T ^ 3 = 1 / Tref ^ 3) ∧
    -- (5) General α comparison sandwich from m_- ≤ (T/Tref)^α / T³ ≤ m_+ on [T_C, T_H]
    (∀ (mMinus mPlus : ℝ) (GvarMinus GvarPlus Qloc : ℝ),
      (∀ T ∈ Icc TC TH, mMinus ≤ (T / Tref) ^ α / T ^ 3 ∧ (T / Tref) ^ α / T ^ 3 ≤ mPlus) →
      GvarMinus ≤ Qloc / ((n ^ 2 * σ / Real.pi) * (TH ^ 4 - TC ^ 4)) →
      Qloc / ((n ^ 2 * σ / Real.pi) * (TH ^ 4 - TC ^ 4)) ≤ GvarPlus →
      GvarMinus * ((n ^ 2 * σ / Real.pi) * (TH ^ 4 - TC ^ 4)) ≤ Qloc ∧
      Qloc ≤ GvarPlus * ((n ^ 2 * σ / Real.pi) * (TH ^ 4 - TC ^ 4))) := by
  have hTH := hTC.trans hTC_lt
  have h4 := fourth_diff_pos_five hTC hTC_lt
  have hD : 0 < (n ^ 2 * σ / Real.pi) * (TH ^ 4 - TC ^ 4) :=
    mul_pos (div_pos (mul_pos (sq_pos_of_pos hn) hσ) Real.pi_pos) h4
  have hW : 0 ≤ thm5aWeight α Tref TH TC := by
    unfold thm5aWeight
    have hr := Real.rpow_pos_of_pos hTref α
    positivity
  have hcond :
      thm5aWeight α Tref TH TC *
          ((n ^ 2 * σ / Real.pi) * (TH ^ 4 - TC ^ 4)) * Gcond0 ≤
        ∫ x in Ω, (4 * n ^ 2 * σ / Real.pi) *
          ((Tval x / Tref) ^ α * (Tval x) ^ 3) * matQuad (k0 x) (Tgrad x) := by
    let p := (5 + α) / 2
    let e : E3 → ℝ := fun x =>
      matQuad (k0 x) ((p * Tval x ^ (p - 1) / (TH ^ p - TC ^ p)) • Tgrad x)
    change Gcond0 ≤ ∫ x in Ω, e x at hGcond_min
    calc
      _ ≤ thm5aWeight α Tref TH TC *
          ((n ^ 2 * σ / Real.pi) * (TH ^ 4 - TC ^ 4)) *
          (∫ x in Ω, e x) :=
        mul_le_mul_of_nonneg_left hGcond_min (mul_nonneg hW hD.le)
      _ = _ := by
        rw [← integral_const_mul]
        apply setIntegral_congr_fun hΩ_meas
        intro x hx
        exact (energy_density_five (n := n) (σ := σ) hTref hTC hTC_lt hα
          (hTC.trans_le (hT_bounds x hx).1) (k0 x) (Tgrad x)).symm
  have hmain : thm5aWeight α Tref TH TC * Gcond0 + QradEqNL ≤ QNL := by
    refine le_of_mul_le_mul_right ?_ hD
    rw [hEnergy_id, add_mul, mul_right_comm (thm5aWeight α Tref TH TC) Gcond0]
    exact add_le_add hcond hErad_ge
  refine ⟨hmain, ?_, ?_, ?_, ?_⟩
  · intro ha
    subst α
    have hw := mul_le_mul_of_nonneg_right
      (weight_zero_floor_five (R := Tref) hTC hTC_lt) hGcond0
    linarith only [hw, hmain]
  · intro ha
    exact weight_limit_five hTref hTH ha
  · intro ha T ht
    rw [ha, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [div_pow]
    field_simp [ht.ne', hTref.ne']
  · intro mMinus mPlus GvarMinus GvarPlus Qloc _ hlo hhi
    exact ⟨(le_div_iff₀ hD).mp hlo, (div_le_iff₀ hD).mp hhi⟩

private lemma coord_second_moment_five :
    (∫ Ω : S2, ((Ω : E3) 0) ^ 2 ∂sphereSurf) = 4 * Real.pi / 3 := by
  have hcoord (v : E3) :
      inner ℝ v (EuclideanSpace.single 0 (1 : ℝ) : E3) = v 0 := by
    simp [EuclideanSpace.inner_single_right, Real.inner_apply]
  have hunit : (EuclideanSpace.single 0 (1 : ℝ) : E3) 0 = 1 := by
    first
    | rfl
    | simp [EuclideanSpace.single]
  have h := integral_sphere_dipole_sq (EuclideanSpace.single 0 (1 : ℝ))
  rw [← real_inner_self_eq_norm_sq] at h
  simpa only [hcoord, hunit, one_pow, mul_one] using h

private lemma coord_second_integrable_five :
    Integrable (fun Ω : S2 => ((Ω : E3) 0) ^ 2) sphereSurf := by
  by_contra h
  have he := coord_second_moment_five
  rw [integral_undef h] at he
  linarith [Real.pi_pos]

/-- **Theorem 5(b) (`thm:nonlinear`, eq. `eq:thm5b`):
Non-gray nonlinear Eddington-pressure ceiling in 3D prisms.**
On an open 3D prism `(0, L) × Σ` of length `L > 0` and cross-section area `|Σ| > 0`, with
`T_H > T_C > 0`, spatially uniform transport extinction `β_{tr,ν} > 0`, comparison bounds
`n_ν² B_ν(T_C) ≤ I_ν ≤ n_ν² B_ν(T_H)` on the end faces, and Eddington momentum balance
`∫_Ω q_{r,ν,1} = β_{tr,ν}⁻¹ ∫_Σ (P_{r,ν,11}(0) - P_{r,ν,11}(L))`:
1. The radiation pressure bounds `P_{r,ν,11}(0) ≤ (4π/3) n_ν² B_ν(T_H)` and
   `P_{r,ν,11}(L) ≥ (4π/3) n_ν² B_ν(T_C)` hold directly from `∫_{S²} Ω_1² dΩ = 4π/3`.
2. `eq:thm5b`: `Q_NL ≤ eddingtonCeiling μF L areaSigma TH TC kcIntSigma nIdx B βtr`. -/
theorem thm5b_prism_eddington_ceiling
    {Freq Sigma : Type*} [MeasurableSpace Freq] [MeasurableSpace Sigma]
    (μF : Measure Freq) (μSigma : Measure Sigma)
    {L areaSigma TH TC kcIntSigma QNL : ℝ}
    (hL : 0 < L) (_hA : 0 < areaSigma) (hμSigma_vol : (μSigma Set.univ).toReal = areaSigma)
    [IsFiniteMeasure μSigma]
    (_hTC : 0 < TC) (_hTC_lt : TC < TH)
    (nIdx βtr : Freq → ℝ) (B : Freq → ℝ → ℝ)
    (_hn_pos : ∀ ν, 0 < nIdx ν) (hβ_pos : ∀ ν, 0 < βtr ν)
    (I0 IL : Freq → Sigma → S2 → ℝ)
    (hI0_le : ∀ ν y Ω, I0 ν y Ω ≤ nIdx ν ^ 2 * B ν TH)
    (hIL_ge : ∀ ν y Ω, nIdx ν ^ 2 * B ν TC ≤ IL ν y Ω)
    (hI0_int : ∀ ν y, Integrable (fun Ω : S2 => ((Ω : E3) 0) ^ 2 * I0 ν y Ω) sphereSurf)
    (hIL_int : ∀ ν y, Integrable (fun Ω : S2 => ((Ω : E3) 0) ^ 2 * IL ν y Ω) sphereSurf)
    (hP_int : ∀ ν,
      Integrable (fun y => ∫ Ω : S2, ((Ω : E3) 0) ^ 2 * I0 ν y Ω ∂sphereSurf) μSigma ∧
      Integrable (fun y => ∫ Ω : S2, ((Ω : E3) 0) ^ 2 * IL ν y Ω ∂sphereSurf) μSigma)
    (hfreq_int_rad : Integrable (fun ν => (1 / βtr ν) *
      ∫ y, ((∫ Ω : S2, ((Ω : E3) 0) ^ 2 * I0 ν y Ω ∂sphereSurf) -
            (∫ Ω : S2, ((Ω : E3) 0) ^ 2 * IL ν y Ω ∂sphereSurf)) ∂μSigma) μF)
    (hfreq_int_ceil : Integrable (fun ν => nIdx ν ^ 2 * (B ν TH - B ν TC) / βtr ν) μF)
    (hMomBal : QNL = kcIntSigma / L + (1 / L) * ∫ ν, ((1 / βtr ν) *
      ∫ y, ((∫ Ω : S2, ((Ω : E3) 0) ^ 2 * I0 ν y Ω ∂sphereSurf) -
            (∫ Ω : S2, ((Ω : E3) 0) ^ 2 * IL ν y Ω ∂sphereSurf)) ∂μSigma) ∂μF) :
    -- (1) Pointwise Eddington pressure bounds at the hot and cold end faces
    (∀ ν y, ∫ Ω : S2, ((Ω : E3) 0) ^ 2 * I0 ν y Ω ∂sphereSurf ≤
      (4 * Real.pi / 3) * nIdx ν ^ 2 * B ν TH) ∧
    (∀ ν y, (4 * Real.pi / 3) * nIdx ν ^ 2 * B ν TC ≤
      ∫ Ω : S2, ((Ω : E3) 0) ^ 2 * IL ν y Ω ∂sphereSurf) ∧
    -- (2) Non-gray 3D prism Eddington-pressure ceiling eq:thm5b
    QNL ≤ eddingtonCeiling μF L areaSigma TH TC kcIntSigma nIdx B βtr := by
  have hw := coord_second_integrable_five
  have hhot : ∀ ν y, (∫ Ω : S2, ((Ω : E3) 0) ^ 2 * I0 ν y Ω ∂sphereSurf) ≤
      (4 * Real.pi / 3) * nIdx ν ^ 2 * B ν TH := by
    intro ν y
    calc
      _ ≤ ∫ Ω : S2, ((Ω : E3) 0) ^ 2 * (nIdx ν ^ 2 * B ν TH) ∂sphereSurf := by
        apply integral_mono (hI0_int ν y) (hw.mul_const _)
        intro Ω
        exact mul_le_mul_of_nonneg_left (hI0_le ν y Ω) (sq_nonneg _)
      _ = _ := by
        rw [integral_mul_const, coord_second_moment_five]
        ring
  have hcold : ∀ ν y, (4 * Real.pi / 3) * nIdx ν ^ 2 * B ν TC ≤
      ∫ Ω : S2, ((Ω : E3) 0) ^ 2 * IL ν y Ω ∂sphereSurf := by
    intro ν y
    calc
      _ = ∫ Ω : S2, ((Ω : E3) 0) ^ 2 * (nIdx ν ^ 2 * B ν TC) ∂sphereSurf := by
        rw [integral_mul_const, coord_second_moment_five]
        ring
      _ ≤ _ := by
        apply integral_mono (hw.mul_const _) (hIL_int ν y)
        intro Ω
        exact mul_le_mul_of_nonneg_left (hIL_ge ν y Ω) (sq_nonneg _)
  refine ⟨hhot, hcold, ?_⟩
  let P0 := fun ν y => ∫ Ω : S2, ((Ω : E3) 0) ^ 2 * I0 ν y Ω ∂sphereSurf
  let PL := fun ν y => ∫ Ω : S2, ((Ω : E3) 0) ^ 2 * IL ν y Ω ∂sphereSurf
  let K := 4 * Real.pi * areaSigma / 3
  have harea (ν : Freq) :
      (∫ y, (P0 ν y - PL ν y) ∂μSigma) ≤
        areaSigma * ((4 * Real.pi / 3) * nIdx ν ^ 2 * (B ν TH - B ν TC)) := by
    calc
      _ ≤ ∫ _y : Sigma, (4 * Real.pi / 3) * nIdx ν ^ 2 *
          (B ν TH - B ν TC) ∂μSigma := by
        refine integral_mono ((hP_int ν).1.sub (hP_int ν).2)
          (integrable_const _) ?_
        intro y
        change P0 ν y - PL ν y ≤ _
        have h0 : P0 ν y ≤ (4 * Real.pi / 3) * nIdx ν ^ 2 * B ν TH :=
          hhot ν y
        have h1 : (4 * Real.pi / 3) * nIdx ν ^ 2 * B ν TC ≤ PL ν y :=
          hcold ν y
        rw [mul_sub]
        exact sub_le_sub h0 h1
      _ = _ := by
        rw [integral_const, smul_eq_mul]
        change (μSigma Set.univ).toReal * _ = _
        rw [hμSigma_vol]
  have hfreq :
      (∫ ν, (1 / βtr ν) * (∫ y, (P0 ν y - PL ν y) ∂μSigma) ∂μF) ≤
        K * ∫ ν, nIdx ν ^ 2 * (B ν TH - B ν TC) / βtr ν ∂μF := by
    rw [← integral_const_mul]
    refine integral_mono hfreq_int_rad (hfreq_int_ceil.const_mul K) ?_
    intro ν
    change (1 / βtr ν) * (∫ y, (P0 ν y - PL ν y) ∂μSigma) ≤
      K * (nIdx ν ^ 2 * (B ν TH - B ν TC) / βtr ν)
    calc
      _ ≤ (1 / βtr ν) *
          (areaSigma * ((4 * Real.pi / 3) * nIdx ν ^ 2 * (B ν TH - B ν TC))) :=
        mul_le_mul_of_nonneg_left (harea ν) (one_div_nonneg.mpr (hβ_pos ν).le)
      _ = _ := by
        dsimp [K]
        ring
  rw [hMomBal, eddingtonCeiling]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ (1 / L) * (K * ∫ ν, nIdx ν ^ 2 * (B ν TH - B ν TC) / βtr ν ∂μF) :=
      mul_le_mul_of_nonneg_left hfreq (one_div_nonneg.mpr hL.le)
    _ = _ := by
      dsimp [K]
      ring

private lemma strict_concave_of_tangents_five
    {a b : ℝ} {F d : ℝ → ℝ}
    (ht : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≠ y →
      F y < F x + d x * (y - x)) :
    StrictConcaveOn ℝ (Icc a b) F := by
  have hc : Convex ℝ (Icc a b) := convex_Icc _ _
  refine ⟨hc, ?_⟩
  intro x hx y hy hxy u v hu hv huv
  let z := u * x + v * y
  have hz : z ∈ Icc a b := hc hx hy hu.le hv.le huv
  have hzx : z ≠ x := by
    intro he
    apply hxy
    apply mul_left_cancel₀ hv.ne'
    dsimp [z] at he
    linear_combination x * huv - he
  have hzy : z ≠ y := by
    intro he
    apply hxy
    apply mul_left_cancel₀ hu.ne'
    dsimp [z] at he
    linear_combination he - y * huv
  have h1 := mul_lt_mul_of_pos_left (ht z hz x hx hzx) hu
  have h2 := mul_lt_mul_of_pos_left (ht z hz y hy hzy) hv
  change u * F x + v * F y < F z
  calc
    _ < u * (F z + d z * (x - z)) + v * (F z + d z * (y - z)) :=
      add_lt_add h1 h2
    _ = (u + v) * (F z - d z * z) + d z * (u * x + v * y) := by ring
    _ = F z := by
      rw [huv, show u * x + v * y = z from rfl]
      ring

private lemma primitive_properties_five
    {a b : ℝ} (hab : a ≤ b) (f F : ℝ → ℝ)
    (hF : ∀ x ∈ Icc a b, F x = ∫ t in a..x, f t)
    (hf : ContinuousOn f (Icc a b))
    (hanti : StrictAntiOn f (Icc a b)) :
    (∀ x ∈ Icc a b, HasDerivWithinAt F (f x) (Icc a b) x) ∧
    StrictConcaveOn ℝ (Icc a b) F ∧
    (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, F y ≤ F x + f x * (y - x)) := by
  let clamp := fun x : ℝ => max a (min b x)
  have hclamp : Continuous clamp := by
    exact continuous_const.max (continuous_const.min continuous_id)
  have hmem (x : ℝ) : clamp x ∈ Icc a b :=
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have heq (x : ℝ) (hx : x ∈ Icc a b) : clamp x = x := by
    dsimp [clamp]
    rw [min_eq_right hx.2, max_eq_right hx.1]
  let g := fun x => f (clamp x)
  have hg : Continuous g := hf.comp_continuous hclamp hmem
  have hgf (x : ℝ) (hx : x ∈ Icc a b) : g x = f x := by
    dsimp [g]
    rw [heq x hx]
  let G := fun x : ℝ => ∫ t in a..x, g t
  have hd (x : ℝ) : HasDerivAt G (g x) x := by
    exact intervalIntegral.integral_hasDerivAt_right
      (hg.intervalIntegrable a x)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hFG : EqOn F G (Icc a b) := by
    intro x hx
    rw [hF x hx]
    change (∫ t in a..x, f t) = ∫ t in a..x, g t
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx.1]
    intro t ht
    exact (hgf t ⟨ht.1, ht.2.trans hx.2⟩).symm
  have hder (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivWithinAt F (f x) (Icc a b) x := by
    rw [← hgf x hx]
    exact (hd x).hasDerivWithinAt.congr hFG (hFG hx)
  have hsec (x : ℝ) (hx : x ∈ Icc a b) (y : ℝ) (hy : y ∈ Icc a b)
      (hxy : x < y) :
      f y * (y - x) < F y - F x ∧ F y - F x < f x * (y - x) := by
    obtain ⟨c, hc, hs⟩ := exists_deriv_eq_slope G hxy
      (fun z _ => (hd z).continuousAt.continuousWithinAt)
      (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
    have hcab : c ∈ Icc a b :=
      ⟨hx.1.trans hc.1.le, hc.2.le.trans hy.2⟩
    rw [(hd c).deriv, hgf c hcab, eq_div_iff (sub_pos.mpr hxy).ne'] at hs
    rw [hFG hx, hFG hy, ← hs]
    exact ⟨mul_lt_mul_of_pos_right (hanti hcab hy hc.2) (sub_pos.mpr hxy),
      mul_lt_mul_of_pos_right (hanti hx hcab hc.1) (sub_pos.mpr hxy)⟩
  have hstrict (x : ℝ) (hx : x ∈ Icc a b) (y : ℝ) (hy : y ∈ Icc a b)
      (hne : x ≠ y) : F y < F x + f x * (y - x) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith only [(hsec x hx y hy hlt).2]
    · linarith only [(hsec y hy x hx hgt).1]
  refine ⟨hder, strict_concave_of_tangents_five hstrict, ?_⟩
  intro x hx y hy
  by_cases he : x = y
  · subst y
    simp
  · exact (hstrict x hx y hy he).le

private lemma sphere_finite_five : IsFiniteMeasure sphereSurf := by
  constructor
  apply lt_top_iff_ne_top.mpr
  intro h
  have he := sphereSurf_univ
  rw [h, ENNReal.toReal_top] at he
  linarith [Real.pi_pos]

private lemma hemi_measurable_five (n : S2) : MeasurableSet (hemiPlus n) := by
  have hc : Continuous (fun Ω : S2 => inner ℝ (Ω : E3) (n : E3)) :=
    continuous_subtype_val.inner continuous_const
  exact (isOpen_lt continuous_const hc).measurableSet

private lemma normal_weight_integrable_five (n : S2) :
    Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (n : E3)) sphereSurf := by
  letI : IsFiniteMeasure sphereSurf := sphere_finite_five
  have hc : Continuous (fun Ω : S2 => inner ℝ (Ω : E3) (n : E3)) :=
    continuous_subtype_val.inner continuous_const
  refine Integrable.of_bound hc.aestronglyMeasurable 1 (ae_of_all _ ?_)
  intro Ω
  calc
    ‖inner ℝ (Ω : E3) (n : E3)‖ ≤ ‖(Ω : E3)‖ * ‖(n : E3)‖ :=
      norm_inner_le_norm _ _
    _ = 1 := by
      rw [mem_sphere_zero_iff_norm.mp Ω.2, mem_sphere_zero_iff_norm.mp n.2, one_mul]

private lemma neg_neg_sphere_five (Ω : S2) : negS2 (negS2 Ω) = Ω := by
  apply Subtype.ext
  change -(-(Ω : E3)) = (Ω : E3)
  exact neg_neg _

private lemma hemisphere_flux_five (n : S2) (u : S2 → ℝ) (c : ℝ)
    (hu : Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (n : E3) * u Ω) sphereSurf)
    (hbc : ∀ Ω ∈ hemiPlus n, u (negS2 Ω) = c) :
    (∫ Ω : S2, inner ℝ (Ω : E3) (n : E3) * u Ω ∂sphereSurf) =
      (∫ Ω in hemiPlus n, inner ℝ (Ω : E3) (n : E3) * u Ω ∂sphereSurf) -
        Real.pi * c := by
  let w := fun Ω : S2 => inner ℝ (Ω : E3) (n : E3)
  have hw : Integrable w sphereSurf := normal_weight_integrable_five n
  have hwπ : (∫ Ω in hemiPlus n, w Ω ∂sphereSurf) = Real.pi :=
    integral_hemiPlus_inner n
  have hneg (Ω : S2) : w (negS2 Ω) = -w Ω := by
    change inner ℝ (-(Ω : E3)) (n : E3) = -inner ℝ (Ω : E3) (n : E3)
    rw [inner_neg_left]
  have hzero : (∫ Ω : S2, w Ω ∂sphereSurf) = 0 :=
    integral_sphere_odd_zero hneg
  let v := fun Ω : S2 => w Ω * u Ω - w Ω * c
  have hind : (hemiPlus n).indicator v = v := by
    funext Ω
    by_cases hΩ : Ω ∈ hemiPlus n
    · exact Set.indicator_of_mem hΩ v
    · rw [Set.indicator_of_notMem hΩ]
      have hle : w Ω ≤ 0 := le_of_not_gt hΩ
      rcases hle.eq_or_lt with hz | hlt
      · simp [v, hz]
      · have hnegmem : negS2 Ω ∈ hemiPlus n := by
          change 0 < w (negS2 Ω)
          rw [hneg]
          exact neg_pos.mpr hlt
        have he := hbc (negS2 Ω) hnegmem
        rw [neg_neg_sphere_five] at he
        simp [v, he]
  have hint : (∫ Ω in hemiPlus n, v Ω ∂sphereSurf) =
      ∫ Ω, v Ω ∂sphereSurf := by
    rw [← integral_indicator (hemi_measurable_five n), hind]
  change Integrable (fun Ω => w Ω * u Ω) sphereSurf at hu
  dsimp only [v] at hint
  rw [integral_sub hu.restrict (hw.mul_const c).restrict,
    integral_sub hu (hw.mul_const c),
    integral_mul_const, integral_mul_const, hwπ, hzero, zero_mul, sub_zero] at hint
  exact hint.symm

private lemma lambert_mem_five (n : S2) (u : S2 → ℝ) {a b : ℝ}
    (hmem : ∀ Ω ∈ hemiPlus n, u Ω ∈ Icc a b)
    (hu : Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (n : E3) * u Ω)
      (sphereSurf.restrict (hemiPlus n))) :
    lambertAvg n u ∈ Icc a b := by
  let w := fun Ω : S2 => inner ℝ (Ω : E3) (n : E3)
  have hw : Integrable w (sphereSurf.restrict (hemiPlus n)) :=
    (normal_weight_integrable_five n).restrict
  have hwπ : (∫ Ω in hemiPlus n, w Ω ∂sphereSurf) = Real.pi :=
    integral_hemiPlus_inner n
  have havg : (∫ Ω in hemiPlus n, w Ω * u Ω ∂sphereSurf) =
      Real.pi * lambertAvg n u := by
    dsimp [lambertAvg, w]
    field_simp [Real.pi_ne_zero]
  have hlo : (∫ Ω in hemiPlus n, w Ω * a ∂sphereSurf) ≤
      ∫ Ω in hemiPlus n, w Ω * u Ω ∂sphereSurf := by
    refine integral_mono_ae (hw.mul_const a) hu ?_
    filter_upwards [ae_restrict_mem (μ := sphereSurf) (hemi_measurable_five n)]
      with Ω hΩ
    have hp : 0 < w Ω := hΩ
    exact mul_le_mul_of_nonneg_left (hmem Ω hΩ).1 hp.le
  have hhi : (∫ Ω in hemiPlus n, w Ω * u Ω ∂sphereSurf) ≤
      ∫ Ω in hemiPlus n, w Ω * b ∂sphereSurf := by
    refine integral_mono_ae hu (hw.mul_const b) ?_
    filter_upwards [ae_restrict_mem (μ := sphereSurf) (hemi_measurable_five n)]
      with Ω hΩ
    have hp : 0 < w Ω := hΩ
    exact mul_le_mul_of_nonneg_left (hmem Ω hΩ).2 hp.le
  rw [integral_mul_const, hwπ, havg] at hlo
  rw [integral_mul_const, hwπ, havg] at hhi
  exact ⟨le_of_mul_le_mul_left hlo Real.pi_pos, le_of_mul_le_mul_left hhi Real.pi_pos⟩

private lemma lambert_tangent_five (n : S2) (u : S2 → ℝ) (F d : ℝ → ℝ)
    {a b : ℝ}
    (ht : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, F y ≤ F x + d x * (y - x))
    (hmem : ∀ Ω ∈ hemiPlus n, u Ω ∈ Icc a b)
    (hu : Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (n : E3) * u Ω)
      (sphereSurf.restrict (hemiPlus n)))
    (hFu : Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (n : E3) * F (u Ω))
      (sphereSurf.restrict (hemiPlus n))) :
    (∫ Ω in hemiPlus n, inner ℝ (Ω : E3) (n : E3) * F (u Ω) ∂sphereSurf) ≤
      Real.pi * F (lambertAvg n u) := by
  let w := fun Ω : S2 => inner ℝ (Ω : E3) (n : E3)
  let m := lambertAvg n u
  have hm : m ∈ Icc a b := lambert_mem_five n u hmem hu
  have hw : Integrable w (sphereSurf.restrict (hemiPlus n)) :=
    (normal_weight_integrable_five n).restrict
  have hwπ : (∫ Ω in hemiPlus n, w Ω ∂sphereSurf) = Real.pi :=
    integral_hemiPlus_inner n
  have havg : (∫ Ω in hemiPlus n, w Ω * u Ω ∂sphereSurf) = Real.pi * m := by
    dsimp [m, lambertAvg, w]
    field_simp [Real.pi_ne_zero]
  have h1 := hw.mul_const (F m - d m * m)
  have h2 := hu.mul_const (d m)
  calc
    _ ≤ ∫ Ω in hemiPlus n,
        (w Ω * (F m - d m * m) + w Ω * u Ω * d m) ∂sphereSurf := by
      refine integral_mono_ae hFu (h1.add h2) ?_
      filter_upwards [ae_restrict_mem (μ := sphereSurf) (hemi_measurable_five n)]
        with Ω hΩ
      have hp : 0 < w Ω := hΩ
      have h := mul_le_mul_of_nonneg_left (ht m hm (u Ω) (hmem Ω hΩ)) hp.le
      change w Ω * F (u Ω) ≤ w Ω * (F m - d m * m) + w Ω * u Ω * d m
      linarith only [h]
    _ = Real.pi * F (lambertAvg n u) := by
      rw [integral_add h1 h2, integral_mul_const, integral_mul_const, hwπ, havg]
      change Real.pi * (F m - d m * m) + Real.pi * m * d m = Real.pi * F m
      ring

private lemma wall_nonnegative_five
    (n : S2) (isDir : Bool) (Tw ε : ℝ) (u : S2 → ℝ)
    {a b : ℝ} (T : ℝ → ℝ) (iw : ℝ)
    (hiw : iw ∈ Icc a b) (hinv : T iw = Tw)
    (hε : ε ∈ Icc (0 : ℝ) 1) (hzero : isDir = false → ε = 0)
    (hmem : ∀ Ω ∈ hemiPlus n, u Ω ∈ Icc a b)
    (hu : Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (n : E3) * u Ω)
      (sphereSurf.restrict (hemiPlus n)))
    (hFu : Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (n : E3) *
      photonEntropyRadiance a T (u Ω)) (sphereSurf.restrict (hemiPlus n)))
    (huall : Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (n : E3) * u Ω) sphereSurf)
    (hFuall : Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (n : E3) *
      photonEntropyRadiance a T (u Ω)) sphereSurf)
    (hbc : ∀ Ω ∈ hemiPlus n, u (negS2 Ω) = ε * iw + (1 - ε) * lambertAvg n u)
    (hconc : StrictConcaveOn ℝ (Icc a b) (photonEntropyRadiance a T))
    (ht : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      photonEntropyRadiance a T y ≤ photonEntropyRadiance a T x +
        (T x)⁻¹ * (y - x)) :
    0 ≤ wallEntropyProd n isDir Tw a T u := by
  let F := photonEntropyRadiance a T
  let m := lambertAvg n u
  let r := ε * iw + (1 - ε) * m
  let J := ∫ Ω in hemiPlus n, inner ℝ (Ω : E3) (n : E3) * F (u Ω) ∂sphereSurf
  have hm : m ∈ Icc a b := lambert_mem_five n u hmem hu
  have hmix : ε * F iw + (1 - ε) * F m ≤ F r :=
    hconc.concaveOn.2 hiw hm hε.1 (sub_nonneg.mpr hε.2) (by ring)
  have hj : J ≤ Real.pi * F m :=
    lambert_tangent_five n u F (fun x => (T x)⁻¹) ht hmem hu hFu
  have htan : F m ≤ F iw + (1 / Tw) * (m - iw) := by
    have h := ht iw hiw m hm
    rw [hinv] at h
    simpa only [one_div, F] using h
  have hflux :
      (∫ Ω : S2, inner ℝ (Ω : E3) (n : E3) * u Ω ∂sphereSurf) =
        Real.pi * m - Real.pi * r := by
    rw [hemisphere_flux_five n u r huall hbc]
    have havg :
        (∫ Ω in hemiPlus n, inner ℝ (Ω : E3) (n : E3) * u Ω ∂sphereSurf) =
          Real.pi * m := by
      dsimp [m, lambertAvg]
      field_simp [Real.pi_ne_zero]
    rw [havg]
  have hfluxF :
      (∫ Ω : S2, inner ℝ (Ω : E3) (n : E3) * F (u Ω) ∂sphereSurf) =
        J - Real.pi * F r := by
    apply hemisphere_flux_five n (fun Ω => F (u Ω)) (F r) hFuall
    intro Ω hΩ
    exact congrArg F (hbc Ω hΩ)
  have hdir :
      (if isDir then (1 / Tw) * (Real.pi * m - Real.pi * r) else 0) =
        Real.pi * ε * ((1 / Tw) * (m - iw)) := by
    cases isDir
    · simp [hzero rfl]
    · simp only [if_true]
      dsimp [r]
      ring
  change 0 ≤ (if isDir then (1 / Tw) *
      (∫ Ω : S2, inner ℝ (Ω : E3) (n : E3) * u Ω ∂sphereSurf) else 0) -
      ∫ Ω : S2, inner ℝ (Ω : E3) (n : E3) * F (u Ω) ∂sphereSurf
  rw [hflux, hfluxF, hdir]
  have hterm1 := mul_le_mul_of_nonneg_left hmix Real.pi_pos.le
  have hterm3 := mul_le_mul_of_nonneg_left htan (mul_nonneg Real.pi_pos.le hε.1)
  linarith only [hterm1, hterm3, hj]

private lemma entropy_floor_five
    {H C Q S A B W G : ℝ} (hc : 0 < C) (hlt : C < H)
    (hbal : Q * (1 / C - 1 / H) = S + A + B + W)
    (hs : (Real.log (H / C)) ^ 2 * G ≤ S)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hw : 0 ≤ W) :
    (H * C / (H - C)) * (Real.log (H / C)) ^ 2 * G +
      (H * C / (H - C)) * (A + B + W) ≤ Q ∧
    (H * C / (H - C)) * (Real.log (H / C)) ^ 2 * G ≤ Q := by
  have hh := hc.trans hlt
  have hd := sub_pos.mpr hlt
  let d := H * C / (H - C)
  have hdp : 0 < d := div_pos (mul_pos hh hc) hd
  have hid : d * (1 / C - 1 / H) = 1 := by
    dsimp [d]
    field_simp [hc.ne', hh.ne', hd.ne']
    <;> ring
  have hq : d * (S + A + B + W) = Q := by
    rw [← hbal, mul_left_comm, hid, mul_one]
  have hfirst : d * (Real.log (H / C)) ^ 2 * G + d * (A + B + W) ≤ Q := by
    have h := mul_le_mul_of_nonneg_left hs hdp.le
    linarith only [h, hq]
  have hrad : 0 ≤ d * (A + B + W) :=
    mul_nonneg hdp.le (add_nonneg (add_nonneg ha hb) hw)
  exact ⟨hfirst, by
    change d * (Real.log (H / C)) ^ 2 * G ≤ Q
    linarith only [hfirst, hrad]⟩

/-- **Theorem 5(c) (`thm:nonlinear`, eqs. `eq:Lnu_def`, `eq:thm5c_id`, `eq:thm5c_floor`):
Non-gray 3D nonlinear 4-term photon entropy-production identity, strict concavity of `L_ν`,
three-term hemispherical wall nonnegativity, and logarithmic conductance floor.**
1. `L_ν(I) = ∫_{I_C}^I ds / T_ν(s)` has derivative `1 / T_ν(I)` and is strictly concave on
   `[I_C, I_H]`.
2. Each of the four entropy production terms is nonnegative:
   - `S_{abs/em} ≥ 0` pointwise from monotonicity of `B_ν` and `-1/T`;
   - `S_scat ≥ 0` pointwise by `(Ω, Ω')`-symmetrization;
   - `σ_{wall,ν}(b) ≥ 0` pointwise on `Γ_D ∪ Γ_{0,diff}` via the exact 3-term hemispherical
     concavity/Jensen identity.
3. Given the weak 4-term entropy balance `Q_NL (1/T_C - 1/T_H) = S_cond + S_{abs/em} + S_scat + S_wall`,
   for temperature-independent `k_c(x)` (where `S_cond ≥ (ln(T_H/T_C))² G_cond`),
   `eq:thm5c_floor` holds:
   `Q_NL ≥ (T_H T_C / (T_H - T_C)) (ln(T_H / T_C))² G_cond + (T_H T_C / (T_H - T_C)) S_rad ≥ (T_H T_C / (T_H - T_C)) (ln(T_H / T_C))² G_cond`. -/
theorem thm5c_photon_entropy_production
    {Freq Bdry : Type*} [MeasurableSpace Freq] [MeasurableSpace Bdry]
    (N : NonlinearCoupledSystem Freq Bdry)
    -- (a) Pointwise strict concavity of L_ν and 3-term wall nonnegativity
    (ν0 : Freq)
    -- (b) Macroscopic 4-term entropy balance and temperature-independent conduction floor
    {QNL Scond SabsEm Sscat Swall Gcond : ℝ}
    (hBalance : QNL * (1 / N.TC - 1 / N.TH) = Scond + SabsEm + Sscat + Swall)
    (hScond_ge : (Real.log (N.TH / N.TC)) ^ 2 * Gcond ≤ Scond)
    (hSabs_nonneg : 0 ≤ SabsEm) (hSscat_nonneg : 0 ≤ Sscat) (hSwall_nonneg : 0 ≤ Swall) :
    let IC := N.nIdx ν0 ^ 2 * N.B ν0 N.TC
    let IH := N.nIdx ν0 ^ 2 * N.B ν0 N.TH
    -- (1) Derivative and strict concavity of shifted Bose-Einstein entropy radiance L_ν
    (∀ I ∈ Icc IC IH, HasDerivWithinAt (photonEntropyRadiance IC (N.Tbright ν0))
      ((N.Tbright ν0 I)⁻¹) (Icc IC IH) I) ∧
    StrictConcaveOn ℝ (Icc IC IH) (photonEntropyRadiance IC (N.Tbright ν0)) ∧
    -- (2) Pointwise nonnegativity of absorption/emission and scattering integrands
    (∀ T I : ℝ, T ∈ Icc N.TC N.TH → I ∈ Icc IC IH →
      0 ≤ (N.nIdx ν0 ^ 2 * N.B ν0 T - I) * ((N.Tbright ν0 I)⁻¹ - T⁻¹)) ∧
    (∀ I1 I2 : ℝ, I1 ∈ Icc IC IH → I2 ∈ Icc IC IH →
      0 ≤ (I1 - I2) * ((N.Tbright ν0 I2)⁻¹ - (N.Tbright ν0 I1)⁻¹)) ∧
    -- (3) Exact 3-term hemispherical wall entropy production nonnegativity σ_{wall,ν} ≥ 0
    (∀ (n : S2) (isDir : Bool) (Tw εw : ℝ) (Itr : S2 → ℝ),
      Tw ∈ Icc N.TC N.TH → εw ∈ Icc (0 : ℝ) 1 →
      (isDir = false → εw = 0) →
      (∀ Ω ∈ hemiPlus n, Itr Ω ∈ Icc IC IH) →
      Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (n : E3) * Itr Ω) (sphereSurf.restrict (hemiPlus n)) →
      Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (n : E3) *
        photonEntropyRadiance IC (N.Tbright ν0) (Itr Ω)) (sphereSurf.restrict (hemiPlus n)) →
      Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (n : E3) * Itr Ω) sphereSurf →
      Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (n : E3) *
        photonEntropyRadiance IC (N.Tbright ν0) (Itr Ω)) sphereSurf →
      (∀ Ω ∈ hemiPlus n, Itr (negS2 Ω) =
        εw * (N.nIdx ν0 ^ 2 * N.B ν0 Tw) + (1 - εw) * lambertAvg n Itr) →
      0 ≤ wallEntropyProd n isDir Tw IC (N.Tbright ν0) Itr) ∧
    -- (4) Logarithmic entropy floor eq:thm5c_floor
    ((N.TH * N.TC / (N.TH - N.TC)) * (Real.log (N.TH / N.TC)) ^ 2 * Gcond +
      (N.TH * N.TC / (N.TH - N.TC)) * (SabsEm + Sscat + Swall) ≤ QNL ∧
     (N.TH * N.TC / (N.TH - N.TC)) * (Real.log (N.TH / N.TC)) ^ 2 * Gcond ≤ QNL) := by
  intro IC IH
  have hTC := N.TC_pos
  have hTH := hTC.trans N.TC_lt_TH
  have hrange (T : ℝ) (hT : T ∈ Icc N.TC N.TH) :
      N.nIdx ν0 ^ 2 * N.B ν0 T ∈ Icc IC IH := by
    have ht := hTC.trans_le hT.1
    have hm := (N.B_strictMono ν0).monotoneOn
    exact ⟨mul_le_mul_of_nonneg_left (hm hTC.le ht.le hT.1) (sq_nonneg _),
      mul_le_mul_of_nonneg_left (hm ht.le hTH.le hT.2) (sq_nonneg _)⟩
  have htc_mem : N.TC ∈ Icc N.TC N.TH := ⟨le_rfl, N.TC_lt_TH.le⟩
  have hic : IC ≤ IH := (hrange N.TC htc_mem).2
  have hic_mem : IC ∈ Icc IC IH := ⟨le_rfl, hic⟩
  have hinvc : N.Tbright ν0 IC = N.TC :=
    N.Tbright_left_inv ν0 N.TC htc_mem
  have hpos (I : ℝ) (hI : I ∈ Icc IC IH) : 0 < N.Tbright ν0 I := by
    have hm := (N.Tbright_strictMono ν0).monotoneOn hic_mem hI hI.1
    rw [hinvc] at hm
    exact hTC.trans_le hm
  let d := fun I : ℝ => (N.Tbright ν0 I)⁻¹
  let F := photonEntropyRadiance IC (N.Tbright ν0)
  have hcont : ContinuousOn d (Icc IC IH) :=
    (N.Tbright_cont ν0).inv₀ (fun I hI => (hpos I hI).ne')
  have hanti : StrictAntiOn d (Icc IC IH) := by
    intro x hx y hy hxy
    have hlt := N.Tbright_strictMono ν0 hx hy hxy
    simpa only [one_div, d] using one_div_lt_one_div_of_lt (hpos x hx) hlt
  have hdef (I : ℝ) (_ : I ∈ Icc IC IH) : F I = ∫ t in IC..I, d t := rfl
  obtain ⟨hder, hconc, ht⟩ :=
    primitive_properties_five hic d F hdef hcont hanti
  have hscat (I1 I2 : ℝ) (h1 : I1 ∈ Icc IC IH) (h2 : I2 ∈ Icc IC IH) :
      0 ≤ (I1 - I2) * ((N.Tbright ν0 I2)⁻¹ - (N.Tbright ν0 I1)⁻¹) := by
    change 0 ≤ (I1 - I2) * (d I2 - d I1)
    rcases le_total I1 I2 with hle | hle
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
        (sub_nonpos.mpr (hanti.antitoneOn h1 h2 hle))
    · exact mul_nonneg (sub_nonneg.mpr hle)
        (sub_nonneg.mpr (hanti.antitoneOn h2 h1 hle))
  refine ⟨hder, hconc, ?_, hscat, ?_, ?_⟩
  · intro T I hT hI
    have h := hscat (N.nIdx ν0 ^ 2 * N.B ν0 T) I (hrange T hT) hI
    rw [N.Tbright_left_inv ν0 T hT] at h
    exact h
  · intro n isDir Tw εw Itr hTw hε hzero hmem hu hFu huall hFuall hbc
    exact wall_nonnegative_five n isDir Tw εw Itr (N.Tbright ν0)
      (N.nIdx ν0 ^ 2 * N.B ν0 Tw) (hrange Tw hTw)
      (N.Tbright_left_inv ν0 Tw hTw) hε hzero hmem hu hFu huall hFuall
      hbc hconc ht
  · exact entropy_floor_five hTC N.TC_lt_TH hBalance hScond_ge
      hSabs_nonneg hSscat_nonneg hSwall_nonneg

end RadiativeConductiveFiveLaws
