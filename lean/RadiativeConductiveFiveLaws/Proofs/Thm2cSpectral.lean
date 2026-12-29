-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RadiativeConductiveFiveLaws.Defs
import Mathlib.Tactic

/-!
# Theorem 2(c): Non-Gray Spectral-Window Shunting and Water-Filling Opacifiers

Formalizes Theorem 2(c) (`thm:composite`, eqs. `eq:window_shunt`, `eq:waterfill`):
1. `thm2c_spectral_window_shunting`: lower bound on `G_coupled` from conduction plus
   frequency-resolved streaming-kernel dual trials, and its spectral-window leak lower bound.
2. `thm2c_water_filling_opacifier`: continuum measure-space KKT optimality of the water-filling
   opacifier profile `β_{0,ν} + Δβ^*_ν = max(β_{0,ν}, λ √(w_ν / c_ν))`, uniqueness of `λ > 0`
   and of the minimizer, and exact closed form `k_R^{min} = (4π / (3 M_0)) (∫ √(c_ν w_ν))²`
   when `β_{0,ν} ≡ 0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeConductiveFiveLaws

/-- **Theorem 2(c)(i) (`thm:composite`, eq. `eq:window_shunt`): Non-gray spectral-window shunting.**
Given a dual-principle inequality `Q² ≤ G_coupled · D` for conduction plus frequency-resolved
streaming-kernel fluxes `(c_0, j_ν)` across frequency space `(Freq, μF)` with positive Planck
weight `w_ν`, cross-sectional area `A > 0`, end-wall emissivities `ε_{1,ν}, ε_{2,ν} ∈ (0, 1]`,
and volume-averaged streaming optical depth `τ̄_{S,ν} ≥ 0`, every spectral window `W ⊆ Freq`
of fractional Planck weight `f_W` enforces both inequalities of `eq:window_shunt`. -/
theorem thm2c_spectral_window_shunting
    {Freq : Type*} [MeasurableSpace Freq] (μF : Measure Freq)
    {A Wtot Gcond Gcoupled Msup : ℝ}
    (w ε1 ε2 τSbar : Freq → ℝ) (W : Set Freq)
    (hA : 0 < A) (hWtot : 0 < Wtot) (hGcond : 0 ≤ Gcond)
    (hW_meas : MeasurableSet W)
    (hw_pos : ∀ ν, 0 < w ν)
    (hWtot_eq : ∫ ν, Real.pi * w ν ∂μF = Wtot)
    (hε1 : ∀ ν, ε1 ν ∈ Ioc (0 : ℝ) 1) (hε2 : ∀ ν, ε2 ν ∈ Ioc (0 : ℝ) 1)
    (hτS : ∀ ν, 0 ≤ τSbar ν)
    (hMsup_pos : 0 < Msup)
    (hMsup_ge : ∀ ν ∈ W, 1 / ε1 ν + 1 / ε2 ν - 1 + τSbar ν ≤ Msup)
    (hint_full : Integrable (fun ν => Real.pi * w ν / (1 / ε1 ν + 1 / ε2 ν - 1 + τSbar ν)) μF)
    (hint_w : Integrable (fun ν => Real.pi * w ν) μF)
    (hdual : ∀ (c0 : ℝ) (qν : Freq → ℝ),
      let rν := fun ν => 1 / ε1 ν + 1 / ε2 ν - 1 + τSbar ν
      Integrable qν μF →
      Integrable (fun ν => rν ν * (qν ν) ^ 2 / (A * Real.pi * w ν)) μF →
      (c0 * Gcond + ∫ ν, qν ν ∂μF) ^ 2 ≤
        Gcoupled * (c0 ^ 2 * Gcond + ∫ ν, rν ν * (qν ν) ^ 2 / (A * Real.pi * w ν) ∂μF)) :
    let fW := (1 / Wtot) * ∫ ν in W, Real.pi * w ν ∂μF
    Gcond + A * ∫ ν, Real.pi * w ν / (1 / ε1 ν + 1 / ε2 ν - 1 + τSbar ν) ∂μF ≤ Gcoupled ∧
    Gcond + Wtot * A * fW / Msup ≤
      Gcond + A * ∫ ν, Real.pi * w ν / (1 / ε1 ν + 1 / ε2 ν - 1 + τSbar ν) ∂μF := by
  dsimp only
  let rν : Freq → ℝ := fun ν => 1 / ε1 ν + 1 / ε2 ν - 1 + τSbar ν
  have hr_ge_one : ∀ ν, 1 ≤ rν ν := fun ν => by
    have h1 : 1 ≤ 1 / ε1 ν := (one_le_div (hε1 ν).1).mpr (hε1 ν).2
    have h2 : 1 ≤ 1 / ε2 ν := (one_le_div (hε2 ν).1).mpr (hε2 ν).2
    have h3 : 0 ≤ τSbar ν := hτS ν
    dsimp only [rν]
    linarith
  have hr_pos : ∀ ν, 0 < rν ν := fun ν => lt_of_lt_of_le zero_lt_one (hr_ge_one ν)
  have hq_pos : ∀ ν, 0 < Real.pi * w ν / rν ν := fun ν =>
    div_pos (mul_pos Real.pi_pos (hw_pos ν)) (hr_pos ν)
  have hμ_ne_zero : μF Set.univ ≠ 0 := by
    intro h0
    have hzero : ∫ ν, Real.pi * w ν ∂μF = 0 := by
      have : μF = 0 := Measure.measure_univ_eq_zero.mp h0
      simp [this]
    linarith
  have hI_pos : 0 < ∫ ν, Real.pi * w ν / rν ν ∂μF := by
    rw [integral_pos_iff_support_of_nonneg (fun ν => le_of_lt (hq_pos ν)) hint_full]
    have hsupp : Function.support (fun ν => Real.pi * w ν / rν ν) = Set.univ := by
      ext ν; exact ⟨fun _ => trivial, fun _ => ne_of_gt (hq_pos ν)⟩
    rw [hsupp]
    exact pos_iff_ne_zero.mpr hμ_ne_zero
  constructor
  · let qν : Freq → ℝ := fun ν => A * (Real.pi * w ν / rν ν)
    have hq_int : Integrable qν μF := hint_full.const_mul A
    have hquad_eq : (fun ν => rν ν * (qν ν) ^ 2 / (A * Real.pi * w ν)) = qν := by
      funext ν
      have hA0 : A ≠ 0 := ne_of_gt hA
      have hpi0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      have hw0 : w ν ≠ 0 := ne_of_gt (hw_pos ν)
      have hr0 : rν ν ≠ 0 := ne_of_gt (hr_pos ν)
      dsimp only [qν]
      field_simp [hA0, hpi0, hw0, hr0]
    have hquad_int : Integrable (fun ν => rν ν * (qν ν) ^ 2 / (A * Real.pi * w ν)) μF := by
      rw [hquad_eq]; exact hq_int
    have hd := hdual 1 qν hq_int hquad_int
    rw [hquad_eq] at hd
    have hq_int_eq : ∫ ν, qν ν ∂μF = A * ∫ ν, Real.pi * w ν / rν ν ∂μF :=
      integral_const_mul A _
    rw [hq_int_eq] at hd
    have hS_pos : 0 < Gcond + A * ∫ ν, Real.pi * w ν / rν ν ∂μF :=
      add_pos_of_nonneg_of_pos hGcond (mul_pos hA hI_pos)
    have hd' : (Gcond + A * ∫ ν, Real.pi * w ν / rν ν ∂μF) ^ 2 ≤
        Gcoupled * (Gcond + A * ∫ ν, Real.pi * w ν / rν ν ∂μF) := by
      simpa [one_mul, one_pow] using hd
    nlinarith
  · have hW_cancel : Wtot * A * ((1 / Wtot) * ∫ ν in W, Real.pi * w ν ∂μF) / Msup =
        A * ∫ ν in W, Real.pi * w ν / Msup ∂μF := by
      have hW0 : Wtot ≠ 0 := ne_of_gt hWtot
      rw [integral_div]
      field_simp [hW0]
    rw [hW_cancel]
    have hmono1 : ∫ ν in W, Real.pi * w ν / Msup ∂μF ≤ ∫ ν in W, Real.pi * w ν / rν ν ∂μF := by
      refine setIntegral_mono_on (hint_w.integrableOn.div_const Msup) hint_full.integrableOn
        hW_meas fun ν hν => ?_
      exact div_le_div_of_nonneg_left (le_of_lt (mul_pos Real.pi_pos (hw_pos ν)))
        (hr_pos ν) (hMsup_ge ν hν)
    have hmono2 : ∫ ν in W, Real.pi * w ν / rν ν ∂μF ≤ ∫ ν, Real.pi * w ν / rν ν ∂μF :=
      setIntegral_le_integral hint_full (Eventually.of_forall fun ν => le_of_lt (hq_pos ν))
    have hle : A * ∫ ν in W, Real.pi * w ν / Msup ∂μF ≤
        A * ∫ ν, Real.pi * w ν / rν ν ∂μF :=
      mul_le_mul_of_nonneg_left (le_trans hmono1 hmono2) (le_of_lt hA)
    linarith

private lemma mul_sqrt_div_eq_sqrt_mul {c w : ℝ} (hc : 0 < c) (_hw : 0 ≤ w) :
    c * Real.sqrt (w / c) = Real.sqrt (c * w) := by
  have hc0 : 0 ≤ c := le_of_lt hc
  calc c * Real.sqrt (w / c)
      = Real.sqrt (c ^ 2) * Real.sqrt (w / c) := by rw [Real.sqrt_sq hc0]
    _ = Real.sqrt (c ^ 2 * (w / c)) := (Real.sqrt_mul (sq_nonneg c) _).symm
    _ = Real.sqrt (c * w) := by
        congr 1
        have hcn : c ≠ 0 := ne_of_gt hc
        field_simp [hcn]

private lemma inv_convex_strict {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ 1 / b - 1 / a + (b - a) / a ^ 2 ∧
    (1 / b - 1 / a + (b - a) / a ^ 2 = 0 ↔ b = a) := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hid : 1 / b - 1 / a + (b - a) / a ^ 2 = (b - a) ^ 2 / (a ^ 2 * b) := by
    field_simp [ha0, hb0]; ring
  rw [hid]
  have hden : 0 < a ^ 2 * b := mul_pos (sq_pos_of_pos ha) hb
  refine ⟨div_nonneg (sq_nonneg _) (le_of_lt hden), ?_⟩
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · linarith [sq_eq_zero_iff.mp h]
    · linarith
  · intro h; left; simp [h]

/-- **Theorem 2(c)(ii) (`thm:composite`, eq. `eq:waterfill`): Water-filling opacifier KKT optimality.**
On a frequency measure space `(Freq, μF)` with measurable `w_ν > 0`, `c_ν > 0`, `β_{0,ν} ≥ 0`,
`∫ √(c_ν w_ν) ∈ (0, ∞)`, `∫ w_ν^{3/2} c_ν^{-1/2} < ∞`, and budget `M_0 > 0`:
1. There exists a unique `λ > 0` such that `∫ c_ν Δβ^*_ν(λ) dν = M_0`, where
   `Δβ^*_ν(λ) = max(0, λ √(w_ν / c_ν) - β_{0,ν})` satisfies
   `β_{0,ν} + Δβ^*_ν(λ) = max(β_{0,ν}, λ √(w_ν / c_ν))`.
2. `Δβ^*` uniquely minimizes `k_R[Δβ] = ∫ 4π w_ν / (3 (β_{0,ν} + Δβ_ν)) dν` over all
   budget-feasible `Δβ ≥ 0` with `∫ c_ν Δβ_ν ≤ M_0` (strict inequality unless `Δβ =ᵐ Δβ^*`).
3. When `β_{0,ν} ≡ 0`, the minimum equals `(4π / (3 M_0)) (∫ √(c_ν w_ν) dν)²`. -/
theorem thm2c_water_filling_opacifier
    {Freq : Type*} [MeasurableSpace Freq] (μF : Measure Freq) [SigmaFinite μF]
    (w c β0 : Freq → ℝ) {M0 : ℝ}
    (hM0 : 0 < M0)
    (hw_meas : Measurable w) (hc_meas : Measurable c) (hβ0_meas : Measurable β0)
    (hw_pos : ∀ ν, 0 < w ν) (hc_pos : ∀ ν, 0 < c ν) (hβ0_nonneg : ∀ ν, 0 ≤ β0 ν)
    (hint_cw : Integrable (fun ν => Real.sqrt (c ν * w ν)) μF)
    (hpos_cw : 0 < ∫ ν, Real.sqrt (c ν * w ν) ∂μF)
    (_hint_wc : Integrable (fun ν => w ν ^ ((3 : ℝ) / 2) / Real.sqrt (c ν)) μF) :
    (∃! lam : ℝ, 0 < lam ∧
      ∫ ν, c ν * waterFillProfile w c β0 lam ν ∂μF = M0) ∧
    (∀ lam : ℝ, 0 < lam →
      ∫ ν, c ν * waterFillProfile w c β0 lam ν ∂μF = M0 →
      let ΔβStar := waterFillProfile w c β0 lam
      (∀ ν, β0 ν + ΔβStar ν = max (β0 ν) (lam * Real.sqrt (w ν / c ν))) ∧
      Integrable (fun ν => (4 * Real.pi * w ν) / (3 * (β0 ν + ΔβStar ν))) μF ∧
      (∀ Δβ : Freq → ℝ,
        (∀ ν, 0 ≤ Δβ ν) →
        (∀ ν, 0 < β0 ν + Δβ ν) →
        Integrable (fun ν => c ν * Δβ ν) μF →
        (∫ ν, c ν * Δβ ν ∂μF ≤ M0) →
        Integrable (fun ν => (4 * Real.pi * w ν) / (3 * (β0 ν + Δβ ν))) μF →
        kR_opacifier μF w β0 ΔβStar ≤ kR_opacifier μF w β0 Δβ ∧
        (kR_opacifier μF w β0 ΔβStar = kR_opacifier μF w β0 Δβ → Δβ =ᵐ[μF] ΔβStar)) ∧
      ((∀ ν, β0 ν = 0) →
        kR_opacifier μF w β0 ΔβStar =
          (4 * Real.pi / (3 * M0)) * (∫ ν, Real.sqrt (c ν * w ν) ∂μF) ^ 2)) := by
  let g : ℝ → Freq → ℝ := fun lam ν => c ν * waterFillProfile w c β0 lam ν
  let F : ℝ → ℝ := fun lam => ∫ ν, g lam ν ∂μF
  have hg_meas : ∀ lam : ℝ, Measurable (g lam) := fun lam => by
    refine hc_meas.mul (measurable_const.max ?_)
    exact (measurable_const.mul ((hw_meas.div hc_meas).sqrt)).sub hβ0_meas
  have hg_nonneg : ∀ lam ν, 0 ≤ g lam ν := fun lam ν =>
    mul_nonneg (le_of_lt (hc_pos ν)) (le_max_left _ _)
  have hg_le : ∀ lam, 0 ≤ lam → ∀ ν, g lam ν ≤ lam * Real.sqrt (c ν * w ν) := by
    intro lam hlam ν
    dsimp only [g, waterFillProfile]
    have h1 : max 0 (lam * Real.sqrt (w ν / c ν) - β0 ν) ≤ lam * Real.sqrt (w ν / c ν) := by
      refine max_le (mul_nonneg hlam (Real.sqrt_nonneg _)) ?_
      linarith [hβ0_nonneg ν]
    calc c ν * max 0 (lam * Real.sqrt (w ν / c ν) - β0 ν)
        ≤ c ν * (lam * Real.sqrt (w ν / c ν)) := mul_le_mul_of_nonneg_left h1 (le_of_lt (hc_pos ν))
      _ = lam * (c ν * Real.sqrt (w ν / c ν)) := by ring
      _ = lam * Real.sqrt (c ν * w ν) := by rw [mul_sqrt_div_eq_sqrt_mul (hc_pos ν) (le_of_lt (hw_pos ν))]
  have hg_int : ∀ lam, 0 ≤ lam → Integrable (g lam) μF := fun lam hlam => by
    refine Integrable.mono' (hint_cw.const_mul lam) (hg_meas lam).aestronglyMeasurable ?_
    refine Eventually.of_forall fun ν => ?_
    rw [Real.norm_of_nonneg (hg_nonneg lam ν)]
    exact hg_le lam hlam ν
  have hg_mono : ∀ {l1 l2 : ℝ}, l1 ≤ l2 → ∀ ν, g l1 ν ≤ g l2 ν := by
    intro l1 l2 hle ν
    dsimp only [g, waterFillProfile]
    refine mul_le_mul_of_nonneg_left (max_le_max_left 0 ?_) (le_of_lt (hc_pos ν))
    have hsq : 0 ≤ Real.sqrt (w ν / c ν) := Real.sqrt_nonneg _
    nlinarith
  have hF_zero : F 0 = 0 := by
    have hz : g 0 = fun _ => 0 := by
      funext ν
      dsimp only [g, waterFillProfile]
      have hle : 0 * Real.sqrt (w ν / c ν) - β0 ν ≤ 0 := by linarith [hβ0_nonneg ν]
      rw [max_eq_left hle, mul_zero]
    simp [F, hz]
  have hF_cont : ContinuousOn F (Ici (0 : ℝ)) := by
    intro l0 hl0
    have hcont_at : ContinuousWithinAt F (Icc 0 (l0 + 1)) l0 := by
      have hdom : ∀ l ∈ Icc (0 : ℝ) (l0 + 1), ∀ᵐ ν ∂μF,
          ‖g l ν‖ ≤ (l0 + 1) * Real.sqrt (c ν * w ν) := by
        intro l hl
        refine Eventually.of_forall fun ν => ?_
        rw [Real.norm_of_nonneg (hg_nonneg l ν)]
        exact le_trans (hg_le l hl.1 ν)
          (mul_le_mul_of_nonneg_right hl.2 (Real.sqrt_nonneg _))
      have hmeas_ev : ∀ᶠ l in 𝓝[Icc (0 : ℝ) (l0 + 1)] l0, AEStronglyMeasurable (g l) μF :=
        Eventually.of_forall fun l => (hg_meas l).aestronglyMeasurable
      have hbound_ev : ∀ᶠ l in 𝓝[Icc (0 : ℝ) (l0 + 1)] l0, ∀ᵐ ν ∂μF,
          ‖g l ν‖ ≤ (l0 + 1) * Real.sqrt (c ν * w ν) :=
        eventually_nhdsWithin_of_forall hdom
      have hcont_pt : ∀ᵐ ν ∂μF, ContinuousWithinAt (fun l => g l ν) (Icc 0 (l0 + 1)) l0 := by
        refine Eventually.of_forall fun ν => ?_
        have hc1 : Continuous (fun l : ℝ => g l ν) := by
          dsimp only [g, waterFillProfile]
          fun_prop
        exact hc1.continuousWithinAt
      exact continuousWithinAt_of_dominated hmeas_ev hbound_ev (hint_cw.const_mul (l0 + 1)) hcont_pt
    have hnhds : Icc (0 : ℝ) (l0 + 1) ∈ 𝓝[Ici (0 : ℝ)] l0 := by
      rw [mem_nhdsWithin]
      refine ⟨Iio (l0 + 1), isOpen_Iio, show l0 < l0 + 1 by linarith, ?_⟩
      intro x ⟨hx1, hx2⟩
      exact ⟨hx2, le_of_lt hx1⟩
    exact hcont_at.mono_of_mem_nhdsWithin hnhds
  -- F(lam) / lam → ∫ √(c w) > 0 as lam → ∞, hence F(lam) → ∞
  have hF_large : ∃ R : ℝ, 0 < R ∧ M0 ≤ F R := by
    let hseq : ℕ → Freq → ℝ := fun n ν => g ((n : ℝ) + 1) ν / ((n : ℝ) + 1)
    have hh_meas : ∀ n, AEStronglyMeasurable (hseq n) μF := fun n =>
      ((hg_meas ((n : ℝ) + 1)).div_const _).aestronglyMeasurable
    have hh_bound : ∀ n, ∀ᵐ ν ∂μF, ‖hseq n ν‖ ≤ Real.sqrt (c ν * w ν) := by
      intro n
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      refine Eventually.of_forall fun ν => ?_
      have hnn : 0 ≤ hseq n ν := div_nonneg (hg_nonneg _ ν) (le_of_lt hn)
      rw [Real.norm_of_nonneg hnn]
      dsimp only [hseq]
      rw [div_le_iff₀ hn]
      simpa [mul_comm] using hg_le ((n : ℝ) + 1) (le_of_lt hn) ν
    have hh_lim : ∀ᵐ ν ∂μF, Tendsto (fun n => hseq n ν) atTop (𝓝 (Real.sqrt (c ν * w ν))) := by
      refine Eventually.of_forall fun ν => ?_
      have hrewrite : ∀ n : ℕ, hseq n ν =
          max 0 (Real.sqrt (c ν * w ν) - c ν * β0 ν / ((n : ℝ) + 1)) := by
        intro n
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        dsimp only [hseq, g, waterFillProfile]
        have hc0 : 0 < c ν := hc_pos ν
        have hmul : c ν * max 0 (((n : ℝ) + 1) * Real.sqrt (w ν / c ν) - β0 ν) =
            max 0 (((n : ℝ) + 1) * Real.sqrt (c ν * w ν) - c ν * β0 ν) := by
          rw [mul_max_of_nonneg _ _ (le_of_lt hc0), mul_zero, mul_sub]
          congr 2
          calc c ν * (((n : ℝ) + 1) * Real.sqrt (w ν / c ν))
              = ((n : ℝ) + 1) * (c ν * Real.sqrt (w ν / c ν)) := by ring
            _ = ((n : ℝ) + 1) * Real.sqrt (c ν * w ν) := by
                rw [mul_sqrt_div_eq_sqrt_mul hc0 (le_of_lt (hw_pos ν))]
        have hmax_div : ∀ a b : ℝ,
            max a b / ((n : ℝ) + 1) = max (a / ((n : ℝ) + 1)) (b / ((n : ℝ) + 1)) := fun a b => by
          rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
              max_mul_of_nonneg _ _ (inv_nonneg.mpr (le_of_lt hn))]
        rw [hmul, hmax_div, zero_div, sub_div, mul_div_cancel_left₀ _ (ne_of_gt hn)]
      simp_rw [hrewrite]
      have hzero_lim : Tendsto (fun n : ℕ => c ν * β0 ν / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hsub_lim : Tendsto (fun n : ℕ => Real.sqrt (c ν * w ν) - c ν * β0 ν / ((n : ℝ) + 1))
          atTop (𝓝 (Real.sqrt (c ν * w ν))) := by
        simpa using tendsto_const_nhds.sub hzero_lim
      have hmax_lim := ((continuous_const (y := (0 : ℝ))).max continuous_id).continuousAt.tendsto.comp hsub_lim
      simpa [Function.comp_def, max_eq_right (Real.sqrt_nonneg _)] using hmax_lim
    have htend : Tendsto (fun n : ℕ => F ((n : ℝ) + 1) / ((n : ℝ) + 1)) atTop
        (𝓝 (∫ ν, Real.sqrt (c ν * w ν) ∂μF)) := by
      have h1 := tendsto_integral_of_dominated_convergence (fun ν => Real.sqrt (c ν * w ν))
        hh_meas hint_cw hh_bound hh_lim
      simpa [F, hseq, integral_div] using h1
    have hev : ∀ᶠ n : ℕ in atTop,
        (∫ ν, Real.sqrt (c ν * w ν) ∂μF) / 2 < F ((n : ℝ) + 1) / ((n : ℝ) + 1) :=
      htend.eventually (Ioi_mem_nhds (by linarith))
    obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hev
    let I0 := ∫ ν, Real.sqrt (c ν * w ν) ∂μF
    obtain ⟨N1, hN1⟩ := exists_nat_gt (2 * M0 / I0)
    let N := max N0 N1
    have hN_ge0 : N0 ≤ N := le_max_left _ _
    have hN_ge1 : (N1 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    have hR_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    refine ⟨(N : ℝ) + 1, hR_pos, ?_⟩
    have hq := hN0 N hN_ge0
    have hR_big : 2 * M0 / I0 < (N : ℝ) + 1 := by linarith
    have hI0_pos : 0 < I0 := hpos_cw
    have hprod : M0 < ((N : ℝ) + 1) * (I0 / 2) := by
      have := (div_lt_iff₀ hI0_pos).mp hR_big
      linarith
    have hF_gt : ((N : ℝ) + 1) * (I0 / 2) < F ((N : ℝ) + 1) := by
      have := (lt_div_iff₀ hR_pos).mp hq
      linarith
    linarith
  have hF_strict_of_pos : ∀ {l1 l2 : ℝ}, 0 < l1 → l1 < l2 → 0 < F l1 → F l1 < F l2 := by
    intro l1 l2 hl1 hlt hFl1
    have hdiff_nn : ∀ ν, 0 ≤ g l2 ν - g l1 ν := fun ν => sub_nonneg.mpr (hg_mono (le_of_lt hlt) ν)
    have hdiff_int : Integrable (fun ν => g l2 ν - g l1 ν) μF :=
      (hg_int l2 (le_of_lt (lt_trans hl1 hlt))).sub (hg_int l1 (le_of_lt hl1))
    have hdiff_pos : 0 < ∫ ν, (g l2 ν - g l1 ν) ∂μF := by
      rw [integral_pos_iff_support_of_nonneg hdiff_nn hdiff_int]
      have hsupp1_pos : 0 < μF (Function.support (g l1)) :=
        (integral_pos_iff_support_of_nonneg (hg_nonneg l1) (hg_int l1 (le_of_lt hl1))).mp hFl1
      refine lt_of_lt_of_le hsupp1_pos (measure_mono ?_)
      intro ν hν
      simp only [Function.mem_support, ne_eq] at hν ⊢
      have hpos1 : 0 < g l1 ν := lt_of_le_of_ne (hg_nonneg l1 ν) (Ne.symm hν)
      have hwf_pos : 0 < waterFillProfile w c β0 l1 ν :=
        pos_of_mul_pos_right hpos1 (le_of_lt (hc_pos ν))
      dsimp only [waterFillProfile] at hwf_pos
      have hact : 0 < l1 * Real.sqrt (w ν / c ν) - β0 ν := by
        by_contra hle
        push_neg at hle
        rw [max_eq_left hle] at hwf_pos
        exact lt_irrefl 0 hwf_pos
      have hsq_pos : 0 < Real.sqrt (w ν / c ν) := Real.sqrt_pos.mpr (div_pos (hw_pos ν) (hc_pos ν))
      have hact2 : 0 < l2 * Real.sqrt (w ν / c ν) - β0 ν := by nlinarith
      have hlt_wf : waterFillProfile w c β0 l1 ν < waterFillProfile w c β0 l2 ν := by
        dsimp only [waterFillProfile]
        rw [max_eq_right (le_of_lt hact), max_eq_right (le_of_lt hact2)]
        nlinarith
      have hlt_g : g l1 ν < g l2 ν := mul_lt_mul_of_pos_left hlt_wf (hc_pos ν)
      linarith
    have hsub_eq : ∫ ν, (g l2 ν - g l1 ν) ∂μF = F l2 - F l1 :=
      integral_sub (hg_int l2 (le_of_lt (lt_trans hl1 hlt))) (hg_int l1 (le_of_lt hl1))
    linarith
  constructor
  · -- Part 1: unique lam > 0 with F lam = M0
    obtain ⟨R, hR_pos, hFR⟩ := hF_large
    have hmem : M0 ∈ Icc (F 0) (F R) := ⟨by linarith [hF_zero], hFR⟩
    obtain ⟨lam, hlam_mem, hFlam⟩ := intermediate_value_Icc (le_of_lt hR_pos)
      (hF_cont.mono fun x hx => hx.1) hmem
    have hlam_pos : 0 < lam := by
      rcases eq_or_lt_of_le hlam_mem.1 with rfl | hpos
      · linarith [hF_zero]
      · exact hpos
    refine ⟨lam, ⟨hlam_pos, hFlam⟩, ?_⟩
    rintro lam' ⟨hlam'_pos, hFlam'⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hF_strict_of_pos hlam'_pos hlt (by linarith : 0 < F lam')
      linarith
    · have := hF_strict_of_pos hlam_pos hgt (by linarith : 0 < F lam)
      linarith
  · -- Part 2 & 3: optimality, uniqueness, and β0 = 0 closed form
    intro lam hlam hFlam
    dsimp only
    set ΔβStar := waterFillProfile w c β0 lam
    have hsum_eq : ∀ ν, β0 ν + ΔβStar ν = max (β0 ν) (lam * Real.sqrt (w ν / c ν)) := fun ν => by
      dsimp only [ΔβStar, waterFillProfile]
      rw [add_max]
      simp
    have hdenom_ge : ∀ ν, lam * Real.sqrt (w ν / c ν) ≤ β0 ν + ΔβStar ν := fun ν => by
      rw [hsum_eq ν]; exact le_max_right _ _
    have hdenom_pos : ∀ ν, 0 < β0 ν + ΔβStar ν := fun ν =>
      lt_of_lt_of_le (mul_pos hlam (Real.sqrt_pos.mpr (div_pos (hw_pos ν) (hc_pos ν)))) (hdenom_ge ν)
    have hkR_star_int : Integrable (fun ν => (4 * Real.pi * w ν) / (3 * (β0 ν + ΔβStar ν))) μF := by
      have hmeas : Measurable (fun ν => (4 * Real.pi * w ν) / (3 * (β0 ν + ΔβStar ν))) := by
        refine (measurable_const.mul hw_meas).div (measurable_const.mul (hβ0_meas.add ?_))
        refine measurable_const.max ((measurable_const.mul ((hw_meas.div hc_meas).sqrt)).sub hβ0_meas)
      refine Integrable.mono' (hint_cw.const_mul (4 * Real.pi / (3 * lam)))
        hmeas.aestronglyMeasurable (Eventually.of_forall fun ν => ?_)
      have hwν : 0 < w ν := hw_pos ν
      have hnn : 0 ≤ (4 * Real.pi * w ν) / (3 * (β0 ν + ΔβStar ν)) :=
        div_nonneg (by positivity) (by linarith [hdenom_pos ν])
      rw [Real.norm_of_nonneg hnn]
      have hlow : 0 < 3 * (lam * Real.sqrt (w ν / c ν)) :=
        mul_pos (by norm_num) (mul_pos hlam (Real.sqrt_pos.mpr (div_pos hwν (hc_pos ν))))
      have h1 : (4 * Real.pi * w ν) / (3 * (β0 ν + ΔβStar ν)) ≤
          (4 * Real.pi * w ν) / (3 * (lam * Real.sqrt (w ν / c ν))) :=
        div_le_div_of_nonneg_left (by positivity) hlow (by linarith [hdenom_ge ν])
      have heq : (4 * Real.pi * w ν) / (3 * (lam * Real.sqrt (w ν / c ν))) =
          (4 * Real.pi / (3 * lam)) * Real.sqrt (c ν * w ν) := by
        have hwc : w ν / Real.sqrt (w ν / c ν) = Real.sqrt (c ν * w ν) := by
          have hsq_pos : 0 < Real.sqrt (w ν / c ν) := Real.sqrt_pos.mpr (div_pos (hw_pos ν) (hc_pos ν))
          rw [div_eq_iff (ne_of_gt hsq_pos)]
          calc w ν = Real.sqrt (w ν ^ 2) := (Real.sqrt_sq (le_of_lt (hw_pos ν))).symm
            _ = Real.sqrt ((c ν * w ν) * (w ν / c ν)) := by
                congr 1; have := ne_of_gt (hc_pos ν); field_simp [this]
            _ = Real.sqrt (c ν * w ν) * Real.sqrt (w ν / c ν) :=
                Real.sqrt_mul (le_of_lt (mul_pos (hc_pos ν) (hw_pos ν))) _
        have hlam0 : lam ≠ 0 := ne_of_gt hlam
        have hsq0 : Real.sqrt (w ν / c ν) ≠ 0 :=
          ne_of_gt (Real.sqrt_pos.mpr (div_pos (hw_pos ν) (hc_pos ν)))
        calc (4 * Real.pi * w ν) / (3 * (lam * Real.sqrt (w ν / c ν)))
            = (4 * Real.pi / (3 * lam)) * (w ν / Real.sqrt (w ν / c ν)) := by
                field_simp [hlam0, hsq0]
          _ = (4 * Real.pi / (3 * lam)) * Real.sqrt (c ν * w ν) := by rw [hwc]
      linarith
    refine ⟨hsum_eq, hkR_star_int, ?_, ?_⟩
    · intro Δβ hΔβ_nn hΔβ_pos hΔβ_c_int hΔβ_bud hΔβ_kR_int
      let D : Freq → ℝ := fun ν =>
        (4 * Real.pi * w ν) / (3 * (β0 ν + Δβ ν)) -
        (4 * Real.pi * w ν) / (3 * (β0 ν + ΔβStar ν)) +
        (4 * Real.pi / (3 * lam ^ 2)) * (c ν * Δβ ν - c ν * ΔβStar ν)
      have hD_nn : ∀ ν, 0 ≤ D ν := fun ν => by
        let a := β0 ν + ΔβStar ν
        let b := β0 ν + Δβ ν
        have ha : 0 < a := hdenom_pos ν
        have hb : 0 < b := hΔβ_pos ν
        have hwν : 0 < w ν := hw_pos ν
        have hconv := (inv_convex_strict ha hb).1
        have hstep1 : 0 ≤ (4 * Real.pi * w ν / 3) * (1 / b - 1 / a + (b - a) / a ^ 2) :=
          mul_nonneg (by positivity) hconv
        have hba : b - a = Δβ ν - ΔβStar ν := by dsimp only [a, b]; ring
        have hextra : 0 ≤ (4 * Real.pi / (3 * lam ^ 2) * c ν - 4 * Real.pi * w ν / (3 * a ^ 2)) *
            (Δβ ν - ΔβStar ν) := by
          by_cases hact : β0 ν ≤ lam * Real.sqrt (w ν / c ν)
          · have ha_eq : a = lam * Real.sqrt (w ν / c ν) := by
              dsimp only [a]; rw [hsum_eq ν, max_eq_right hact]
            have ha_sq : a ^ 2 = lam ^ 2 * (w ν / c ν) := by
              rw [ha_eq, mul_pow, Real.sq_sqrt (le_of_lt (div_pos hwν (hc_pos ν)))]
            have hcoeff : 4 * Real.pi / (3 * lam ^ 2) * c ν - 4 * Real.pi * w ν / (3 * a ^ 2) = 0 := by
              rw [ha_sq]
              have hlam0 : lam ≠ 0 := ne_of_gt hlam
              have hc0 : c ν ≠ 0 := ne_of_gt (hc_pos ν)
              have hw0 : w ν ≠ 0 := ne_of_gt hwν
              field_simp [hlam0, hc0, hw0]
              ring
            rw [hcoeff, zero_mul]
          · have hact' : lam * Real.sqrt (w ν / c ν) < β0 ν := lt_of_not_ge hact
            have hstar0 : ΔβStar ν = 0 := by
              dsimp only [ΔβStar, waterFillProfile]
              exact max_eq_left (by linarith)
            have hdiff_nn : 0 ≤ Δβ ν - ΔβStar ν := by rw [hstar0]; linarith [hΔβ_nn ν]
            have ha_ge : lam * Real.sqrt (w ν / c ν) ≤ a := hdenom_ge ν
            have ha_sq_ge : lam ^ 2 * (w ν / c ν) ≤ a ^ 2 := by
              have hpos_l : 0 ≤ lam * Real.sqrt (w ν / c ν) :=
                mul_nonneg (le_of_lt hlam) (Real.sqrt_nonneg _)
              have hsq := mul_self_le_mul_self hpos_l ha_ge
              rw [← sq, ← sq, mul_pow, Real.sq_sqrt (le_of_lt (div_pos hwν (hc_pos ν)))] at hsq
              exact hsq
            have hcoeff_nn : 0 ≤ 4 * Real.pi / (3 * lam ^ 2) * c ν - 4 * Real.pi * w ν / (3 * a ^ 2) := by
              have h1 : 4 * Real.pi * w ν / (3 * a ^ 2) ≤
                  4 * Real.pi * w ν / (3 * (lam ^ 2 * (w ν / c ν))) := by
                refine div_le_div_of_nonneg_left (by positivity) ?_ (by linarith)
                exact mul_pos (by norm_num) (mul_pos (sq_pos_of_pos hlam) (div_pos hwν (hc_pos ν)))
              have h2 : 4 * Real.pi * w ν / (3 * (lam ^ 2 * (w ν / c ν))) =
                  4 * Real.pi / (3 * lam ^ 2) * c ν := by
                have hlam0 : lam ≠ 0 := ne_of_gt hlam
                have hc0 : c ν ≠ 0 := ne_of_gt (hc_pos ν)
                have hw0 : w ν ≠ 0 := ne_of_gt hwν
                field_simp [hlam0, hc0, hw0]
              linarith
            exact mul_nonneg hcoeff_nn hdiff_nn
        have hD_eq : D ν = (4 * Real.pi * w ν / 3) * (1 / b - 1 / a + (b - a) / a ^ 2) +
            (4 * Real.pi / (3 * lam ^ 2) * c ν - 4 * Real.pi * w ν / (3 * a ^ 2)) *
              (Δβ ν - ΔβStar ν) := by
          dsimp only [D]
          rw [hba]
          change 4 * Real.pi * w ν / (3 * b) - 4 * Real.pi * w ν / (3 * a) +
              4 * Real.pi / (3 * lam ^ 2) * (c ν * Δβ ν - c ν * ΔβStar ν) = _
          have ha0 : a ≠ 0 := ne_of_gt ha
          have hb0 : b ≠ 0 := ne_of_gt hb
          have hlam0 : lam ≠ 0 := ne_of_gt hlam
          field_simp [ha0, hb0, hlam0]
          ring
        linarith
      have hD_int : Integrable D μF :=
        (hΔβ_kR_int.sub hkR_star_int).add
          ((hΔβ_c_int.sub (hg_int lam (le_of_lt hlam))).const_mul _)
      have hD_int_eq : ∫ ν, D ν ∂μF =
          (kR_opacifier μF w β0 Δβ - kR_opacifier μF w β0 ΔβStar) +
          (4 * Real.pi / (3 * lam ^ 2)) * ((∫ ν, c ν * Δβ ν ∂μF) - M0) := by
        have hsub1 : Integrable (fun ν => (4 * Real.pi * w ν) / (3 * (β0 ν + Δβ ν)) -
            (4 * Real.pi * w ν) / (3 * (β0 ν + ΔβStar ν))) μF := hΔβ_kR_int.sub hkR_star_int
        have hsub2 : Integrable (fun ν => (4 * Real.pi / (3 * lam ^ 2)) *
            (c ν * Δβ ν - c ν * ΔβStar ν)) μF :=
          (hΔβ_c_int.sub (hg_int lam (le_of_lt hlam))).const_mul _
        have hadd := integral_add hsub1 hsub2
        have h1 := integral_sub hΔβ_kR_int hkR_star_int
        have h2 := integral_sub hΔβ_c_int (hg_int lam (le_of_lt hlam))
        have h3 : (∫ ν, (4 * Real.pi / (3 * lam ^ 2)) * (c ν * Δβ ν - c ν * ΔβStar ν) ∂μF) =
            (4 * Real.pi / (3 * lam ^ 2)) * ∫ ν, (c ν * Δβ ν - c ν * ΔβStar ν) ∂μF :=
          integral_const_mul _ _
        dsimp only [D, kR_opacifier]
        rw [hadd, h1, h3, h2]
        have hF' : (∫ ν, c ν * ΔβStar ν ∂μF) = M0 := hFlam
        rw [hF']
      have hD_int_nn : 0 ≤ ∫ ν, D ν ∂μF := integral_nonneg hD_nn
      have hbud_term : (4 * Real.pi / (3 * lam ^ 2)) * ((∫ ν, c ν * Δβ ν ∂μF) - M0) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      refine ⟨by linarith, ?_⟩
      intro heq
      have hD_zero : ∫ ν, D ν ∂μF = 0 := by linarith
      have hD_ae : D =ᵐ[μF] 0 :=
        (integral_eq_zero_iff_of_nonneg hD_nn hD_int).mp hD_zero
      filter_upwards [hD_ae] with ν hDν
      simp only [Pi.zero_apply] at hDν
      let a := β0 ν + ΔβStar ν
      let b := β0 ν + Δβ ν
      have ha : 0 < a := hdenom_pos ν
      have hb : 0 < b := hΔβ_pos ν
      have hwν : 0 < w ν := hw_pos ν
      have hba : b - a = Δβ ν - ΔβStar ν := by dsimp only [a, b]; ring
      have hstep1 : 0 ≤ (4 * Real.pi * w ν / 3) * (1 / b - 1 / a + (b - a) / a ^ 2) :=
        mul_nonneg (by positivity) (inv_convex_strict ha hb).1
      have hextra : 0 ≤ (4 * Real.pi / (3 * lam ^ 2) * c ν - 4 * Real.pi * w ν / (3 * a ^ 2)) *
          (Δβ ν - ΔβStar ν) := by
        by_cases hact : β0 ν ≤ lam * Real.sqrt (w ν / c ν)
        · have ha_eq : a = lam * Real.sqrt (w ν / c ν) := by
            dsimp only [a]; rw [hsum_eq ν, max_eq_right hact]
          have ha_sq : a ^ 2 = lam ^ 2 * (w ν / c ν) := by
            rw [ha_eq, mul_pow, Real.sq_sqrt (le_of_lt (div_pos hwν (hc_pos ν)))]
          have hcoeff : 4 * Real.pi / (3 * lam ^ 2) * c ν - 4 * Real.pi * w ν / (3 * a ^ 2) = 0 := by
            rw [ha_sq]
            have hlam0 : lam ≠ 0 := ne_of_gt hlam
            have hc0 : c ν ≠ 0 := ne_of_gt (hc_pos ν)
            have hw0 : w ν ≠ 0 := ne_of_gt hwν
            field_simp [hlam0, hc0, hw0]
            ring
          rw [hcoeff, zero_mul]
        · have hact' : lam * Real.sqrt (w ν / c ν) < β0 ν := lt_of_not_ge hact
          have hstar0 : ΔβStar ν = 0 := by
            dsimp only [ΔβStar, waterFillProfile]
            exact max_eq_left (by linarith)
          have hdiff_nn : 0 ≤ Δβ ν - ΔβStar ν := by rw [hstar0]; linarith [hΔβ_nn ν]
          have ha_sq_ge : lam ^ 2 * (w ν / c ν) ≤ a ^ 2 := by
            have hpos_l : 0 ≤ lam * Real.sqrt (w ν / c ν) :=
              mul_nonneg (le_of_lt hlam) (Real.sqrt_nonneg _)
            have hsq := mul_self_le_mul_self hpos_l (hdenom_ge ν)
            rw [← sq, ← sq, mul_pow, Real.sq_sqrt (le_of_lt (div_pos hwν (hc_pos ν)))] at hsq
            exact hsq
          have hcoeff_nn : 0 ≤ 4 * Real.pi / (3 * lam ^ 2) * c ν - 4 * Real.pi * w ν / (3 * a ^ 2) := by
            have h1 : 4 * Real.pi * w ν / (3 * a ^ 2) ≤
                4 * Real.pi * w ν / (3 * (lam ^ 2 * (w ν / c ν))) := by
              refine div_le_div_of_nonneg_left (by positivity) ?_ (by linarith)
              exact mul_pos (by norm_num) (mul_pos (sq_pos_of_pos hlam) (div_pos hwν (hc_pos ν)))
            have h2 : 4 * Real.pi * w ν / (3 * (lam ^ 2 * (w ν / c ν))) =
                4 * Real.pi / (3 * lam ^ 2) * c ν := by
              have hlam0 : lam ≠ 0 := ne_of_gt hlam
              have hc0 : c ν ≠ 0 := ne_of_gt (hc_pos ν)
              have hw0 : w ν ≠ 0 := ne_of_gt hwν
              field_simp [hlam0, hc0, hw0]
            linarith
          exact mul_nonneg hcoeff_nn hdiff_nn
      have hD_eq : D ν = (4 * Real.pi * w ν / 3) * (1 / b - 1 / a + (b - a) / a ^ 2) +
          (4 * Real.pi / (3 * lam ^ 2) * c ν - 4 * Real.pi * w ν / (3 * a ^ 2)) *
            (Δβ ν - ΔβStar ν) := by
        dsimp only [D]
        rw [hba]
        change 4 * Real.pi * w ν / (3 * b) - 4 * Real.pi * w ν / (3 * a) +
            4 * Real.pi / (3 * lam ^ 2) * (c ν * Δβ ν - c ν * ΔβStar ν) = _
        have ha0 : a ≠ 0 := ne_of_gt ha
        have hb0 : b ≠ 0 := ne_of_gt hb
        have hlam0 : lam ≠ 0 := ne_of_gt hlam
        field_simp [ha0, hb0, hlam0]
        ring
      have hstep1_zero : (4 * Real.pi * w ν / 3) * (1 / b - 1 / a + (b - a) / a ^ 2) = 0 := by
        linarith
      have hconv_zero : 1 / b - 1 / a + (b - a) / a ^ 2 = 0 :=
        (mul_eq_zero.mp hstep1_zero).resolve_left (by positivity)
      have hba_eq : b = a := (inv_convex_strict ha hb).2.mp hconv_zero
      dsimp only [a, b] at hba_eq
      linarith
    · -- β0 ≡ 0 closed form
      intro hβ0_zero
      have hM0_eq : M0 = lam * ∫ ν, Real.sqrt (c ν * w ν) ∂μF := by
        rw [← hFlam]
        have hfun : (fun ν => c ν * ΔβStar ν) = fun ν => lam * Real.sqrt (c ν * w ν) := by
          funext ν
          dsimp only [ΔβStar, waterFillProfile]
          rw [hβ0_zero ν, sub_zero, max_eq_right (mul_nonneg (le_of_lt hlam) (Real.sqrt_nonneg _))]
          calc c ν * (lam * Real.sqrt (w ν / c ν))
              = lam * (c ν * Real.sqrt (w ν / c ν)) := by ring
            _ = lam * Real.sqrt (c ν * w ν) := by
                rw [mul_sqrt_div_eq_sqrt_mul (hc_pos ν) (le_of_lt (hw_pos ν))]
        rw [hfun, integral_const_mul]
      have hkR_eq : kR_opacifier μF w β0 ΔβStar =
          (4 * Real.pi / (3 * lam)) * ∫ ν, Real.sqrt (c ν * w ν) ∂μF := by
        dsimp only [kR_opacifier]
        have hfun : (fun ν => (4 * Real.pi * w ν) / (3 * (β0 ν + ΔβStar ν))) =
            fun ν => (4 * Real.pi / (3 * lam)) * Real.sqrt (c ν * w ν) := by
          funext ν
          rw [hsum_eq ν, hβ0_zero ν, max_eq_right (mul_nonneg (le_of_lt hlam) (Real.sqrt_nonneg _))]
          have hwc : w ν / Real.sqrt (w ν / c ν) = Real.sqrt (c ν * w ν) := by
            have hsq_pos : 0 < Real.sqrt (w ν / c ν) := Real.sqrt_pos.mpr (div_pos (hw_pos ν) (hc_pos ν))
            rw [div_eq_iff (ne_of_gt hsq_pos)]
            calc w ν = Real.sqrt (w ν ^ 2) := (Real.sqrt_sq (le_of_lt (hw_pos ν))).symm
              _ = Real.sqrt ((c ν * w ν) * (w ν / c ν)) := by
                  congr 1; have := ne_of_gt (hc_pos ν); field_simp [this]
              _ = Real.sqrt (c ν * w ν) * Real.sqrt (w ν / c ν) :=
                  Real.sqrt_mul (le_of_lt (mul_pos (hc_pos ν) (hw_pos ν))) _
          have hlam0 : lam ≠ 0 := ne_of_gt hlam
          have hsq0 : Real.sqrt (w ν / c ν) ≠ 0 :=
            ne_of_gt (Real.sqrt_pos.mpr (div_pos (hw_pos ν) (hc_pos ν)))
          calc (4 * Real.pi * w ν) / (3 * (lam * Real.sqrt (w ν / c ν)))
              = (4 * Real.pi / (3 * lam)) * (w ν / Real.sqrt (w ν / c ν)) := by
                  field_simp [hlam0, hsq0]
            _ = (4 * Real.pi / (3 * lam)) * Real.sqrt (c ν * w ν) := by rw [hwc]
        rw [hfun, integral_const_mul]
      rw [hkR_eq, hM0_eq]
      have hlam0 : lam ≠ 0 := ne_of_gt hlam
      have hI0 : (∫ ν, Real.sqrt (c ν * w ν) ∂μF) ≠ 0 := ne_of_gt hpos_cw
      field_simp [hlam0, hI0]

end RadiativeConductiveFiveLaws
