-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RadiativeConductiveFiveLaws.Defs
public import RadiativeConductiveFiveLaws.Proofs.SphereAux
import Mathlib.Tactic

/-!
# Theorem 3: Albedo Monotonicity and Exact Nonlinear `T^{3/2}` Graded-Extinction Floor

Formalizes Theorem 3 (`thm:scattering`, Section 5):
- Part 3a (`thm3a_albedo_monotonicity`, eqs. `eq:legendre_sign`, `eq:omega_mono`):
  Exact 3D albedo monotonicity under the Legendre sign condition (`g_odd ≤ 0`, `g_even ≥ 0`),
  pure-scattering minimality, isotropic and Rayleigh instances, and fixed-`β_tr` minimality.
- Part 3b (`thm3b_graded_extinction_floor`, eqs. `eq:grading_ineq`, `eq:qmin`):
  Exact 1D nonlinear `T^{3/2}` graded-extinction floor (`64/75`), `q ≥ q_min` with iff
  characterization and explicit `C¹` realization, strict improvement over `q_unif`, and exact
  global `10%` max reduction (`q_min / q_unif ≥ 9/10`, equality iff `T_C = 0` and `A = B`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeConductiveFiveLaws

set_option maxHeartbeats 800000

private lemma sphere_finite_thm3 : IsFiniteMeasure sphereSurf := by
  constructor
  apply lt_top_iff_ne_top.mpr
  intro h
  have h' := sphereSurf_univ
  rw [h, ENNReal.toReal_top] at h'
  linarith [Real.pi_pos]

private lemma odd_contraction_thm3
    {Freq Bdry : Type*} [MeasurableSpace Freq] [MeasurableSpace Bdry]
    (sys1 sys2 : CoupledLinearSystem Freq Bdry)
    (hSameΦ : sys1.Φ = sys2.Φ)
    (hSameβ : ∀ ν x, sys1.β ν x = sys2.β ν x)
    (hκ_le : ∀ ν x, sys2.κ ν x ≤ sys1.κ ν x)
    (hP_odd_nsd : ∀ ν x (f : S2 → ℝ), IsL2S2 f → (∀ Ω, f (negS2 Ω) = -f Ω) →
      ∫ Ω : S2, f Ω * sys1.Pscat ν x f Ω ∂sphereSurf ≤ 0)
    (ν : Freq) (x : E3) (w v1 : S2 → ℝ)
    (hw_L2 : IsL2S2 w)
    (hv1_L2 : IsL2S2 v1)
    (hw_odd : ∀ Ω, w (negS2 Ω) = -w Ω)
    (hw_eq : ∀ Ω, sys2.Ccoll ν x w Ω = sys1.CsqrtM ν x v1 Ω)
    (hw_P_int : Integrable (fun Ω : S2 => w Ω * sys1.Pscat ν x w Ω) sphereSurf) :
    (∫ Ω : S2, (sys2.CsqrtM ν x w Ω) ^ 2 ∂sphereSurf) ≤
      ∫ Ω : S2, (v1 Ω) ^ 2 ∂sphereSurf := by
  have hw_int1 : Integrable (fun Ω : S2 => (sys1.CsqrtM ν x w Ω) ^ 2) sphereSurf :=
    (sys1.CsqrtM_L2 ν x w hw_L2).2
  have hv1_int : Integrable (fun Ω : S2 => (v1 Ω) ^ 2) sphereSurf := hv1_L2.2
  have hsq2 : (∫ Ω : S2, (sys2.CsqrtM ν x w Ω) ^ 2 ∂sphereSurf) =
      sys2.κ ν x * (∫ Ω : S2, w Ω * w Ω ∂sphereSurf) +
      sys2.σs ν x * (∫ Ω : S2, w Ω * (w Ω - sys1.Pscat ν x w Ω) ∂sphereSurf) := by
    have h1 := sys2.CsqrtM_sq ν x w w hw_L2 hw_L2 hw_odd hw_odd
    simp only [sq]
    rw [h1]
    simp only [CoupledLinearSystem.Pscat, hSameΦ]
  have hsq1 : (∫ Ω : S2, (sys1.CsqrtM ν x w Ω) ^ 2 ∂sphereSurf) =
      sys1.κ ν x * (∫ Ω : S2, w Ω * w Ω ∂sphereSurf) +
      sys1.σs ν x * (∫ Ω : S2, w Ω * (w Ω - sys1.Pscat ν x w Ω) ∂sphereSurf) := by
    have h1 := sys1.CsqrtM_sq ν x w w hw_L2 hw_L2 hw_odd hw_odd
    simp only [sq]
    rw [h1]
    rfl
  have hA_le_B : (∫ Ω : S2, (sys1.CsqrtM ν x w Ω) ^ 2 ∂sphereSurf) ≤
      ∫ Ω : S2, (sys2.CsqrtM ν x w Ω) ^ 2 ∂sphereSurf := by
    rw [hsq1, hsq2]
    have hβeq : sys1.κ ν x + sys1.σs ν x = sys2.κ ν x + sys2.σs ν x := hSameβ ν x
    have hΔ : 0 ≤ sys1.κ ν x - sys2.κ ν x := sub_nonneg.mpr (hκ_le ν x)
    have hI0_le_I1 : (∫ Ω : S2, w Ω * w Ω ∂sphereSurf) ≤
        ∫ Ω : S2, w Ω * (w Ω - sys1.Pscat ν x w Ω) ∂sphereSurf := by
      have hww : Integrable (fun Ω : S2 => w Ω * w Ω) sphereSurf := by
        simpa only [sq] using hw_L2.2
      have hfun : (fun Ω : S2 => w Ω * (w Ω - sys1.Pscat ν x w Ω)) =
          fun Ω => w Ω * w Ω - w Ω * sys1.Pscat ν x w Ω := by
        funext Ω; ring
      rw [hfun, integral_sub hww hw_P_int]
      linarith [hP_odd_nsd ν x w hw_L2 hw_odd]
    have hσ : sys2.σs ν x - sys1.σs ν x = sys1.κ ν x - sys2.κ ν x := by linarith
    have hdiff :
        (sys2.κ ν x * (∫ Ω : S2, w Ω * w Ω ∂sphereSurf) +
         sys2.σs ν x * (∫ Ω : S2, w Ω * (w Ω - sys1.Pscat ν x w Ω) ∂sphereSurf)) -
        (sys1.κ ν x * (∫ Ω : S2, w Ω * w Ω ∂sphereSurf) +
         sys1.σs ν x * (∫ Ω : S2, w Ω * (w Ω - sys1.Pscat ν x w Ω) ∂sphereSurf)) =
        (sys1.κ ν x - sys2.κ ν x) *
          ((∫ Ω : S2, w Ω * (w Ω - sys1.Pscat ν x w Ω) ∂sphereSurf) -
           (∫ Ω : S2, w Ω * w Ω ∂sphereSurf)) := by
      linear_combination (∫ Ω : S2, w Ω * (w Ω - sys1.Pscat ν x w Ω) ∂sphereSurf) * hσ
    nlinarith [mul_nonneg hΔ (sub_nonneg.mpr hI0_le_I1)]
  have hB_eq_ip : (∫ Ω : S2, (sys2.CsqrtM ν x w Ω) ^ 2 ∂sphereSurf) =
      ∫ Ω : S2, sys1.CsqrtM ν x w Ω * v1 Ω ∂sphereSurf := by
    have h1 : (∫ Ω : S2, (sys2.CsqrtM ν x w Ω) ^ 2 ∂sphereSurf) =
        ∫ Ω : S2, w Ω * sys2.CsqrtM ν x (sys2.CsqrtM ν x w) Ω ∂sphereSurf := by
      simp only [sq]
      exact sys2.CsqrtM_symm ν x w (sys2.CsqrtM ν x w) hw_L2 (sys2.CsqrtM_L2 ν x w hw_L2)
    have h2 : ∀ Ω, sys2.CsqrtM ν x (sys2.CsqrtM ν x w) Ω = sys1.CsqrtM ν x v1 Ω := by
      intro Ω
      rw [sys2.CsqrtM_sq_apply ν x w hw_L2 hw_odd Ω]
      exact hw_eq Ω
    rw [h1]
    simp_rw [h2]
    exact (sys1.CsqrtM_symm ν x w v1 hw_L2 hv1_L2).symm
  by_cases hip : Integrable (fun Ω : S2 => sys1.CsqrtM ν x w Ω * v1 Ω) sphereSurf
  · have hnonneg : 0 ≤ ∫ Ω : S2, (sys1.CsqrtM ν x w Ω - v1 Ω) ^ 2 ∂sphereSurf :=
      integral_nonneg (fun _ => sq_nonneg _)
    have hexp : (fun Ω : S2 => (sys1.CsqrtM ν x w Ω - v1 Ω) ^ 2) =
        fun Ω => (sys1.CsqrtM ν x w Ω) ^ 2 - 2 * (sys1.CsqrtM ν x w Ω * v1 Ω) + (v1 Ω) ^ 2 := by
      funext Ω; ring
    have h12 : Integrable (fun Ω : S2 => (sys1.CsqrtM ν x w Ω) ^ 2 - 2 * (sys1.CsqrtM ν x w Ω * v1 Ω)) sphereSurf :=
      hw_int1.sub (hip.const_mul 2)
    rw [hexp, integral_add h12 hv1_int,
      integral_sub hw_int1 (hip.const_mul 2), integral_const_mul] at hnonneg
    linarith
  · rw [hB_eq_ip, integral_undef hip]
    exact integral_nonneg (fun _ => sq_nonneg _)

private lemma even_monotone_thm3
    {Freq Bdry : Type*} [MeasurableSpace Freq] [MeasurableSpace Bdry]
    (sys1 sys2 : CoupledLinearSystem Freq Bdry)
    (hSameΦ : sys1.Φ = sys2.Φ)
    (hSameβ : ∀ ν x, sys1.β ν x = sys2.β ν x)
    (hκ_le : ∀ ν x, sys2.κ ν x ≤ sys1.κ ν x)
    (hP_even_psd : ∀ ν x (f : S2 → ℝ), IsL2S2 f → (∀ Ω, f (negS2 Ω) = f Ω) →
      0 ≤ ∫ Ω : S2, f Ω * sys1.Pscat ν x f Ω ∂sphereSurf)
    (ν : Freq) (x : E3) (u : S2 → ℝ) (θ : ℝ)
    (hu_L2 : IsL2S2 u)
    (hu_even : ∀ Ω, u (negS2 Ω) = u Ω)
    (hu_scat : Integrable (fun Ω : S2 => u Ω * (u Ω - sys1.Pscat ν x u Ω)) sphereSurf)
    (hPu_int : Integrable (sys1.Pscat ν x u) sphereSurf)
    (hu_Φ : ∀ Ω : S2, Integrable (fun Ω' : S2 => sys1.Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * u Ω') sphereSurf) :
    sys2.σs ν x * (∫ Ω : S2, u Ω * (u Ω - sys2.Pscat ν x u Ω) ∂sphereSurf) +
      sys2.κ ν x * (∫ Ω : S2, (u Ω - θ) ^ 2 ∂sphereSurf) ≤
    sys1.σs ν x * (∫ Ω : S2, u Ω * (u Ω - sys1.Pscat ν x u Ω) ∂sphereSurf) +
      sys1.κ ν x * (∫ Ω : S2, (u Ω - θ) ^ 2 ∂sphereSurf) := by
  let : IsFiniteMeasure sphereSurf := sphere_finite_thm3
  have hu_int : Integrable u sphereSurf := isL2S2_integrable hu_L2
  have hu_sq : Integrable (fun Ω : S2 => (u Ω) ^ 2) sphereSurf := hu_L2.2
  have hPeq : sys2.Pscat ν x u = sys1.Pscat ν x u := by
    funext Ω; simp [CoupledLinearSystem.Pscat, hSameΦ]
  rw [hPeq]
  have hβeq : sys1.κ ν x + sys1.σs ν x = sys2.κ ν x + sys2.σs ν x := hSameβ ν x
  have hΔ : 0 ≤ sys1.κ ν x - sys2.κ ν x := sub_nonneg.mpr (hκ_le ν x)
  have hσ : sys2.σs ν x - sys1.σs ν x = sys1.κ ν x - sys2.κ ν x := by linarith
  have hΦ1_int : ∀ Ω : S2, Integrable (fun Ω' : S2 => sys1.Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * (1 : ℝ)) sphereSurf := by
    intro Ω
    by_contra h
    have h1 := sys1.Pscat_const ν x 1 Ω
    rw [integral_undef h, mul_zero] at h1
    exact zero_ne_one h1
  have hPsub : ∀ Ω : S2, sys1.Pscat ν x (fun ω => u ω - θ) Ω = sys1.Pscat ν x u Ω - θ := by
    intro Ω
    unfold CoupledLinearSystem.Pscat
    have hmul : (fun Ω' : S2 => sys1.Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * (u Ω' - θ)) =
        fun Ω' : S2 => sys1.Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * u Ω' -
          sys1.Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * θ := by
      funext Ω'; ring
    have hΦθ : Integrable (fun Ω' : S2 => sys1.Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * θ) sphereSurf := by
      have heq : (fun Ω' : S2 => sys1.Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * θ) =
          fun Ω' : S2 => (sys1.Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * (1 : ℝ)) * θ := by
        funext Ω'; ring
      rw [heq]; exact (hΦ1_int Ω).mul_const θ
    rw [hmul, integral_sub (hu_Φ Ω) hΦθ, mul_sub, sys1.Pscat_const ν x θ Ω]
  have huP_int : Integrable (fun Ω : S2 => u Ω * sys1.Pscat ν x u Ω) sphereSurf := by
    have heq : (fun Ω : S2 => u Ω * sys1.Pscat ν x u Ω) =
        fun Ω => (u Ω) ^ 2 - u Ω * (u Ω - sys1.Pscat ν x u Ω) := by
      funext Ω; ring
    rw [heq]
    exact hu_sq.sub hu_scat
  have hsymm1 : (∫ Ω : S2, sys1.Pscat ν x u Ω ∂sphereSurf) = ∫ Ω : S2, u Ω ∂sphereSurf := by
    have h := sys1.Pscat_symm ν x (fun _ => 1) u (isL2S2_const 1) hu_L2
    simp only [one_mul] at h
    have h1 : ∀ Ω : S2, (1 / (4 * Real.pi)) *
        ∫ Ω' : S2, sys1.Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * (1 : ℝ) ∂sphereSurf = 1 :=
      fun Ω => sys1.Pscat_const ν x 1 Ω
    simp_rw [h1, one_mul] at h
    exact h
  have hpsd : 0 ≤ ∫ Ω : S2, (u Ω - θ) * sys1.Pscat ν x (fun ω => u ω - θ) Ω ∂sphereSurf :=
    hP_even_psd ν x (fun ω => u ω - θ) (isL2S2_sub hu_L2 (isL2S2_const θ)) (fun Ω => by rw [hu_even Ω])
  have hpsd_eq :
      (∫ Ω : S2, (u Ω - θ) * sys1.Pscat ν x (fun ω => u ω - θ) Ω ∂sphereSurf) =
      (∫ Ω : S2, (u Ω - θ) ^ 2 ∂sphereSurf) -
        (∫ Ω : S2, u Ω * (u Ω - sys1.Pscat ν x u Ω) ∂sphereSurf) := by
    simp_rw [hPsub]
    have hL : (fun Ω : S2 => (u Ω - θ) * (sys1.Pscat ν x u Ω - θ)) =
        fun Ω => u Ω * sys1.Pscat ν x u Ω - θ * sys1.Pscat ν x u Ω - θ * u Ω + θ ^ 2 := by
      funext Ω; ring
    have hR1 : (fun Ω : S2 => (u Ω - θ) ^ 2) =
        fun Ω => (u Ω) ^ 2 - 2 * θ * u Ω + θ ^ 2 := by
      funext Ω; ring
    have hR2 : (fun Ω : S2 => u Ω * (u Ω - sys1.Pscat ν x u Ω)) =
        fun Ω => (u Ω) ^ 2 - u Ω * sys1.Pscat ν x u Ω := by
      funext Ω; ring
    have hL1 : Integrable (fun Ω : S2 => u Ω * sys1.Pscat ν x u Ω - θ * sys1.Pscat ν x u Ω) sphereSurf :=
      huP_int.sub (hPu_int.const_mul θ)
    have hL2 : Integrable (fun Ω : S2 => u Ω * sys1.Pscat ν x u Ω - θ * sys1.Pscat ν x u Ω - θ * u Ω) sphereSurf :=
      hL1.sub (hu_int.const_mul θ)
    have hR1i : Integrable (fun Ω : S2 => (u Ω) ^ 2 - 2 * θ * u Ω) sphereSurf :=
      hu_sq.sub (hu_int.const_mul (2 * θ))
    rw [hL, hR1, hR2,
      integral_add hL2 (integrable_const _),
      integral_sub hL1 (hu_int.const_mul θ),
      integral_sub huP_int (hPu_int.const_mul θ),
      integral_add hR1i (integrable_const _),
      integral_sub hu_sq (hu_int.const_mul (2 * θ)),
      integral_sub hu_sq huP_int,
      integral_const_mul, integral_const_mul, integral_const_mul, hsymm1]
    ring
  have hineq : (∫ Ω : S2, u Ω * (u Ω - sys1.Pscat ν x u Ω) ∂sphereSurf) ≤
      ∫ Ω : S2, (u Ω - θ) ^ 2 ∂sphereSurf := by linarith
  have hdiff :
      (sys1.σs ν x * (∫ Ω : S2, u Ω * (u Ω - sys1.Pscat ν x u Ω) ∂sphereSurf) +
       sys1.κ ν x * (∫ Ω : S2, (u Ω - θ) ^ 2 ∂sphereSurf)) -
      (sys2.σs ν x * (∫ Ω : S2, u Ω * (u Ω - sys1.Pscat ν x u Ω) ∂sphereSurf) +
       sys2.κ ν x * (∫ Ω : S2, (u Ω - θ) ^ 2 ∂sphereSurf)) =
      (sys1.κ ν x - sys2.κ ν x) *
        ((∫ Ω : S2, (u Ω - θ) ^ 2 ∂sphereSurf) -
         (∫ Ω : S2, u Ω * (u Ω - sys1.Pscat ν x u Ω) ∂sphereSurf)) := by
    linear_combination -(∫ Ω : S2, u Ω * (u Ω - sys1.Pscat ν x u Ω) ∂sphereSurf) * hσ
  nlinarith [mul_nonneg hΔ (sub_nonneg.mpr hineq)]

/-- **Theorem 3(a) (`thm:scattering`, eqs. `eq:legendre_sign`, `eq:omega_mono`):**
1. **Spectral eigenvalue monotonicity under Legendre sign condition:** For fixed total extinction
   `β ≥ 0` and Legendre moments `g_ℓ ∈ [-1, 1]` satisfying `g_{2k+1} ≤ 0` and `g_{2k+2} ≥ 0`
   (verified explicitly for isotropic `g_{ℓ≥1} = 0` and Rayleigh `g_1 = 0, g_2 = 1/10, g_{ℓ≥3} = 0`),
   whenever `0 ≤ ω_1 ≤ ω_2 ≤ 1`:
   - every odd collision eigenvalue `β(1 - ω g_{2k+1})` is non-decreasing in `ω`,
   - every even (`ℓ ≥ 2`) collision eigenvalue `β(1 - ω g_{2k+2})` is non-increasing in `ω`,
   - the absorption rate `β(1 - ω)` is non-increasing in `ω`.
2. **Global 3D variational monotonicity (`eq:omega_mono`):** Given two `CoupledLinearSystem`s
   `S_1, S_2` sharing geometry, conductivity, wall emissivity, total extinction `β`, and phase
   function `Φ` with `κ_2 ≤ κ_1` (`ω_1 ≤ ω_2`), under the `L²(S²)` Funk–Hecke operator sign
   conditions (`hP_even_psd`, `hP_odd_nsd`) and measurable `L²_-(S²)` Lax–Milgram inversion
   (`hC2_surj`), proves `G_2 ≤ G_1`.
3. **Fixed-`β_{tr}` eigenvalue criterion:** Holding `β_{tr} > 0` and `g_1 < 1` fixed, substituting
   `σ_s = (β_{tr} - κ)/(1 - g_1)` makes odd (`ℓ ≥ 3`) eigenvalues non-increasing in `κ` when
   `g_ℓ ≤ g_1` and even (`ℓ ≥ 2`) eigenvalues non-decreasing in `κ` when `g_ℓ ≥ g_1`. -/
theorem thm3a_albedo_monotonicity
    {Freq Bdry : Type*} [MeasurableSpace Freq] [MeasurableSpace Bdry]
    (sys1 sys2 : CoupledLinearSystem Freq Bdry)
    (hSameΩ : sys1.Ω = sys2.Ω) (hSameF : sys1.μF = sys2.μF) (hSamew : sys1.w = sys2.w)
    (hSameB : sys1.μB = sys2.μB) (hSameΓH : sys1.ΓH = sys2.ΓH) (hSameΓC : sys1.ΓC = sys2.ΓC)
    (hSameΓspec : sys1.Γ0spec = sys2.Γ0spec) (hSameΓdiff : sys1.Γ0diff = sys2.Γ0diff)
    (hSamenorm : sys1.normal = sys2.normal) (hSamerefl : sys1.reflDir = sys2.reflDir)
    (hSameθw : sys1.θw = sys2.θw) (hSameεw : sys1.εw = sys2.εw)
    (hSamekc : sys1.kc = sys2.kc) (hSameΦ : sys1.Φ = sys2.Φ)
    (hSameH1bc : sys1.IsH1bc = sys2.IsH1bc) (hSameW : sys1.IsW = sys2.IsW)
    (hSameβ : ∀ ν x, sys1.β ν x = sys2.β ν x)
    (hκ_le : ∀ ν x, sys2.κ ν x ≤ sys1.κ ν x)
    -- Funk–Hecke operator consequence of Legendre sign conditions g_{2k} ≥ 0 and g_{2k+1} ≤ 0 on L²(S²):
    (hP_even_psd : ∀ ν x (f : S2 → ℝ), IsL2S2 f → (∀ Ω, f (negS2 Ω) = f Ω) →
      0 ≤ ∫ Ω : S2, f Ω * sys1.Pscat ν x f Ω ∂sphereSurf)
    (hP_odd_nsd : ∀ ν x (f : S2 → ℝ), IsL2S2 f → (∀ Ω, f (negS2 Ω) = -f Ω) →
      ∫ Ω : S2, f Ω * sys1.Pscat ν x f Ω ∂sphereSurf ≤ 0)
    -- Coercive L²_-(S²) Lax–Milgram inversion of C_{ν,-}(ω_2) ≥ β I > 0 producing a measurable
    -- contracted odd field family w (with v_2 = C_{-,2}^{1/2} w) for any primal-admissible (θ_1, u_1, v_1):
    (hC2_surj : ∀ (θ1 : H1Field Bdry) (u1 : Freq → WField Bdry) (v1 : Freq → E3 → S2 → ℝ),
      sys1.PrimalAdmissible θ1 u1 v1 →
      ∃ w : Freq → E3 → S2 → ℝ,
        (∀ ν x, 0 < sys2.β ν x →
          IsL2S2 (w ν x) ∧
          (∀ Ω, w ν x (negS2 Ω) = -w ν x Ω) ∧
          (∀ Ω, sys2.Ccoll ν x (w ν x) Ω = (u1 ν).stream x Ω) ∧
          Integrable (fun Ω : S2 => w ν x Ω * sys1.Pscat ν x (w ν x) Ω) sphereSurf) ∧
        (∀ ν x, Integrable (sys1.Pscat ν x ((u1 ν).val x)) sphereSurf) ∧
        (let v2 : Freq → E3 → S2 → ℝ := fun ν x Ω =>
          if 0 < sys2.β ν x then sys2.CsqrtM ν x (w ν x) Ω else 0
         (∀ ν, AEStronglyMeasurable (fun x => ∫ Ω : S2, (v2 ν x Ω) ^ 2 ∂sphereSurf) (volume.restrict sys2.Ω)) ∧
         (∀ ν, AEStronglyMeasurable (fun x => sys2.σs ν x *
           ∫ Ω : S2, (u1 ν).val x Ω * ((u1 ν).val x Ω - sys2.Pscat ν x ((u1 ν).val x) Ω) ∂sphereSurf)
           (volume.restrict sys2.Ω)) ∧
         (∀ ν, AEStronglyMeasurable (fun x => sys2.κ ν x *
           ∫ Ω : S2, ((u1 ν).val x Ω - θ1.val x) ^ 2 ∂sphereSurf) (volume.restrict sys2.Ω)) ∧
         AEStronglyMeasurable (fun ν => sys2.w ν * sys2.EradFreq θ1 (u1 ν) (v2 ν) ν) sys2.μF))
    (G1 G2 : ℝ)
    (hG1 : ∃ θ1 u1 v1, sys1.PrimalAdmissible θ1 u1 v1 ∧ G1 = sys1.JP θ1 u1 v1)
    (hG2 : ∀ θ u v, sys2.PrimalAdmissible θ u v → G2 ≤ sys2.JP θ u v) :
    -- (a) Pointwise Legendre sign eigenvalue monotonicity for all β ≥ 0 and 0 ≤ ω1 ≤ ω2 ≤ 1
    (∀ (β ω1 ω2 : ℝ) (g : ℕ → ℝ), 0 ≤ β → 0 ≤ ω1 → ω1 ≤ ω2 → ω2 ≤ 1 →
      (∀ k, g (2 * k + 1) ≤ 0) → (∀ k, 0 ≤ g (2 * k + 2)) →
      (∀ k, β * (1 - ω1 * g (2 * k + 1)) ≤ β * (1 - ω2 * g (2 * k + 1))) ∧
      (∀ k, β * (1 - ω2 * g (2 * k + 2)) ≤ β * (1 - ω1 * g (2 * k + 2))) ∧
      β * (1 - ω2) ≤ β * (1 - ω1)) ∧
    -- (b) Rayleigh scattering satisfies the Legendre sign condition
    (let gRay : ℕ → ℝ := fun ℓ => if ℓ = 2 then 1 / 10 else 0
     (∀ k, gRay (2 * k + 1) ≤ 0) ∧ (∀ k, 0 ≤ gRay (2 * k + 2))) ∧
    -- (c) Global 3D variational inequality G_coupled[ω2] ≤ G_coupled[ω1]
    G2 ≤ G1 ∧
    -- (d) Fixed-β_tr eigenvalue criterion for pure-scattering minimality
    (∀ (βtr κ g1 gℓ : ℝ), 0 < βtr → 0 ≤ κ → κ ≤ βtr → g1 < 1 →
      let eigOf := fun k => βtr * ((1 - gℓ) / (1 - g1)) + k * ((gℓ - g1) / (1 - g1))
      (gℓ ≤ g1 → eigOf κ ≤ eigOf 0) ∧ (g1 ≤ gℓ → eigOf 0 ≤ eigOf κ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro β ω1 ω2 g hβ _ hω _ hodd heven
    refine ⟨fun k => ?_, fun k => ?_, ?_⟩
    · have h1 : ω2 * g (2 * k + 1) ≤ ω1 * g (2 * k + 1) := mul_le_mul_of_nonpos_right hω (hodd k)
      nlinarith
    · have h1 : ω1 * g (2 * k + 2) ≤ ω2 * g (2 * k + 2) := mul_le_mul_of_nonneg_right hω (heven k)
      nlinarith
    · nlinarith
  · refine ⟨fun k => ?_, fun k => ?_⟩
    · have hne : 2 * k + 1 ≠ 2 := by omega
      simp [hne]
    · dsimp only
      split_ifs <;> norm_num
  · rcases hG1 with ⟨θ1, u1, v1, hadm1, rfl⟩
    obtain ⟨wChoice, hwSpec, hPu1_int, hm_v2, hm_scat2, hm_abs2, hm_freq2⟩ :=
      hC2_surj θ1 u1 v1 hadm1
    let v2 : Freq → E3 → S2 → ℝ := fun ν x Ω =>
      if 0 < sys2.β ν x then sys2.CsqrtM ν x (wChoice ν x) Ω else 0
    have hv2_le : ∀ ν x, x ∈ sys2.Ω →
        (∫ Ω : S2, (v2 ν x Ω) ^ 2 ∂sphereSurf) ≤ ∫ Ω : S2, (v1 ν x Ω) ^ 2 ∂sphereSurf := by
      intro ν x hx
      have hx1 : x ∈ sys1.Ω := by rwa [hSameΩ]
      by_cases hβ : 0 < sys2.β ν x
      · simp only [v2, if_pos hβ]
        obtain ⟨hwL2, hodd, heq, hPint⟩ := hwSpec ν x hβ
        have heq' : ∀ Ω, sys2.Ccoll ν x (wChoice ν x) Ω = sys1.CsqrtM ν x (v1 ν x) Ω := by
          intro Ω; rw [heq Ω, hadm1.hsqrt ν x hx1 Ω]
        exact odd_contraction_thm3 sys1 sys2 hSameΦ hSameβ hκ_le hP_odd_nsd ν x
          (wChoice ν x) (v1 ν x) hwL2 (hadm1.hL2_v ν x) hodd heq' hPint
      · simp only [v2, if_neg hβ, zero_pow (by norm_num : (2 : ℕ) ≠ 0), integral_zero]
        exact integral_nonneg (fun _ => sq_nonneg _)
    have hint_v2 : ∀ ν, Integrable (fun x => ∫ Ω : S2, (v2 ν x Ω) ^ 2 ∂sphereSurf) (volume.restrict sys2.Ω) := by
      intro ν
      have h1 : Integrable (fun x => ∫ Ω : S2, (v1 ν x Ω) ^ 2 ∂sphereSurf) (volume.restrict sys2.Ω) := by
        rw [← hSameΩ]; exact hadm1.hint_v ν
      refine h1.mono' (hm_v2 ν) ?_
      filter_upwards [ae_restrict_mem sys2.measurableSet_Ω] with x hx
      rw [Real.norm_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
      exact hv2_le ν x hx
    have hbulk_le : ∀ ν x,
        sys2.σs ν x * (∫ Ω : S2, (u1 ν).val x Ω * ((u1 ν).val x Ω - sys2.Pscat ν x ((u1 ν).val x) Ω) ∂sphereSurf) +
        sys2.κ ν x * (∫ Ω : S2, ((u1 ν).val x Ω - θ1.val x) ^ 2 ∂sphereSurf) ≤
        sys1.σs ν x * (∫ Ω : S2, (u1 ν).val x Ω * ((u1 ν).val x Ω - sys1.Pscat ν x ((u1 ν).val x) Ω) ∂sphereSurf) +
        sys1.κ ν x * (∫ Ω : S2, ((u1 ν).val x Ω - θ1.val x) ^ 2 ∂sphereSurf) := by
      intro ν x
      exact even_monotone_thm3 sys1 sys2 hSameΦ hSameβ hκ_le hP_even_psd ν x ((u1 ν).val x) (θ1.val x)
        (hadm1.hL2_u ν x) (hadm1.heven ν x) (hadm1.hint_scat_ang ν x).1
        (hPu1_int ν x) (hadm1.hint_scat_ang ν x).2
    have hint_scat2 : ∀ ν, Integrable (fun x => sys2.σs ν x *
        ∫ Ω : S2, (u1 ν).val x Ω * ((u1 ν).val x Ω - sys2.Pscat ν x ((u1 ν).val x) Ω) ∂sphereSurf)
        (volume.restrict sys2.Ω) := by
      intro ν
      have hsum : Integrable (fun x =>
          sys1.σs ν x * (∫ Ω : S2, (u1 ν).val x Ω * ((u1 ν).val x Ω - sys1.Pscat ν x ((u1 ν).val x) Ω) ∂sphereSurf) +
          sys1.κ ν x * (∫ Ω : S2, ((u1 ν).val x Ω - θ1.val x) ^ 2 ∂sphereSurf)) (volume.restrict sys2.Ω) := by
        rw [← hSameΩ]; exact (hadm1.hint_scat ν).add (hadm1.hint_abs ν)
      refine hsum.mono' (hm_scat2 ν) (ae_of_all _ fun x => ?_)
      have hnn1 : 0 ≤ sys2.σs ν x * ∫ Ω : S2, (u1 ν).val x Ω * ((u1 ν).val x Ω - sys2.Pscat ν x ((u1 ν).val x) Ω) ∂sphereSurf :=
        mul_nonneg (sys2.σs_nonneg ν x) (sys2.I_sub_Pscat_nonneg ν x ((u1 ν).val x) (hadm1.hL2_u ν x))
      have hnn2 : 0 ≤ sys2.κ ν x * ∫ Ω : S2, ((u1 ν).val x Ω - θ1.val x) ^ 2 ∂sphereSurf :=
        mul_nonneg (sys2.κ_nonneg ν x) (integral_nonneg (fun _ => sq_nonneg _))
      rw [Real.norm_of_nonneg hnn1]
      linarith [hbulk_le ν x]
    have hint_abs2 : ∀ ν, Integrable (fun x => sys2.κ ν x *
        ∫ Ω : S2, ((u1 ν).val x Ω - θ1.val x) ^ 2 ∂sphereSurf) (volume.restrict sys2.Ω) := by
      intro ν
      have h1 : Integrable (fun x => sys1.κ ν x * ∫ Ω : S2, ((u1 ν).val x Ω - θ1.val x) ^ 2 ∂sphereSurf)
          (volume.restrict sys2.Ω) := by
        rw [← hSameΩ]; exact hadm1.hint_abs ν
      refine h1.mono' (hm_abs2 ν) (ae_of_all _ fun x => ?_)
      have hnn : 0 ≤ ∫ Ω : S2, ((u1 ν).val x Ω - θ1.val x) ^ 2 ∂sphereSurf :=
        integral_nonneg (fun _ => sq_nonneg _)
      rw [Real.norm_of_nonneg (mul_nonneg (sys2.κ_nonneg ν x) hnn)]
      exact mul_le_mul_of_nonneg_right (hκ_le ν x) hnn
    have hBwall_eq : ∀ ν, sys2.Bwall ν (u1 ν) = sys1.Bwall ν (u1 ν) := by
      intro ν
      simp only [CoupledLinearSystem.Bwall, CoupledLinearSystem.ΓD,
        hSameΓH, hSameΓC, hSameΓdiff, hSameB, hSameεw, hSamenorm, hSameθw]
    have hEradFreq_nonneg : ∀ ν, 0 ≤ sys2.EradFreq θ1 (u1 ν) (v2 ν) ν := by
      intro ν
      unfold CoupledLinearSystem.EradFreq CoupledLinearSystem.Bwall
      have h1 : 0 ≤ ∫ x in sys2.Ω, ∫ Ω : S2, (v2 ν x Ω) ^ 2 ∂sphereSurf :=
        integral_nonneg (fun _ => integral_nonneg (fun _ => sq_nonneg _))
      have h2 : 0 ≤ ∫ x in sys2.Ω, sys2.σs ν x *
          ∫ Ω : S2, (u1 ν).val x Ω * ((u1 ν).val x Ω - sys2.Pscat ν x ((u1 ν).val x) Ω) ∂sphereSurf :=
        integral_nonneg (fun x => mul_nonneg (sys2.σs_nonneg ν x) (sys2.I_sub_Pscat_nonneg ν x ((u1 ν).val x) (hadm1.hL2_u ν x)))
      have h3 : 0 ≤ ∫ x in sys2.Ω, sys2.κ ν x * ∫ Ω : S2, ((u1 ν).val x Ω - θ1.val x) ^ 2 ∂sphereSurf :=
        integral_nonneg (fun x => mul_nonneg (sys2.κ_nonneg ν x) (integral_nonneg (fun _ => sq_nonneg _)))
      have h4 : 0 ≤ ∫ b in sys2.ΓD, 2 * Real.pi * (sys2.εw ν b / (2 - sys2.εw ν b)) *
          (lambertAvg (sys2.normal b) ((u1 ν).tr b) - sys2.θw b) ^ 2 ∂sys2.μB := by
        refine integral_nonneg (fun b => ?_)
        have hε := sys2.εw_mem ν b
        have h2e : 0 < 2 - sys2.εw ν b := by linarith [hε.2]
        have hdiv : 0 ≤ sys2.εw ν b / (2 - sys2.εw ν b) := div_nonneg hε.1 h2e.le
        have hpi : 0 ≤ 2 * Real.pi := by positivity
        exact mul_nonneg (mul_nonneg hpi hdiv) (sq_nonneg _)
      have h5 : 0 ≤ ∫ b in sys2.ΓD ∪ sys2.Γ0diff, 2 * ∫ Ω in hemiPlus (sys2.normal b),
          inner ℝ (Ω : E3) (sys2.normal b : E3) *
            (lambertFluct (sys2.normal b) ((u1 ν).tr b) Ω) ^ 2 ∂sphereSurf ∂sys2.μB := by
        refine integral_nonneg (fun b => mul_nonneg (by norm_num) ?_)
        have hmeas : MeasurableSet (hemiPlus (sys2.normal b)) :=
          (isOpen_lt continuous_const (continuous_subtypeVal.inner continuous_const)).measurableSet
        refine setIntegral_nonneg hmeas (fun Ω hΩ => ?_)
        exact mul_nonneg (le_of_lt hΩ) (sq_nonneg _)
      linarith
    have hEradFreq_le : ∀ ν, sys2.EradFreq θ1 (u1 ν) (v2 ν) ν ≤ sys1.EradFreq θ1 (u1 ν) (v1 ν) ν := by
      intro ν
      unfold CoupledLinearSystem.EradFreq
      rw [hBwall_eq ν]
      have hv_int_le : (∫ x in sys2.Ω, ∫ Ω : S2, (v2 ν x Ω) ^ 2 ∂sphereSurf) ≤
          ∫ x in sys1.Ω, ∫ Ω : S2, (v1 ν x Ω) ^ 2 ∂sphereSurf := by
        rw [hSameΩ]
        refine integral_mono_ae (hint_v2 ν) (by rw [← hSameΩ]; exact hadm1.hint_v ν) ?_
        filter_upwards [ae_restrict_mem sys2.measurableSet_Ω] with x hx
        exact hv2_le ν x hx
      have hbulk_int_le :
          (∫ x in sys2.Ω, sys2.σs ν x *
            ∫ Ω : S2, (u1 ν).val x Ω * ((u1 ν).val x Ω - sys2.Pscat ν x ((u1 ν).val x) Ω) ∂sphereSurf) +
          (∫ x in sys2.Ω, sys2.κ ν x * ∫ Ω : S2, ((u1 ν).val x Ω - θ1.val x) ^ 2 ∂sphereSurf) ≤
          (∫ x in sys1.Ω, sys1.σs ν x *
            ∫ Ω : S2, (u1 ν).val x Ω * ((u1 ν).val x Ω - sys1.Pscat ν x ((u1 ν).val x) Ω) ∂sphereSurf) +
          (∫ x in sys1.Ω, sys1.κ ν x * ∫ Ω : S2, ((u1 ν).val x Ω - θ1.val x) ^ 2 ∂sphereSurf) := by
        have hs1 : Integrable (fun x => sys1.σs ν x *
            ∫ Ω : S2, (u1 ν).val x Ω * ((u1 ν).val x Ω - sys1.Pscat ν x ((u1 ν).val x) Ω) ∂sphereSurf)
            (volume.restrict sys2.Ω) := by rw [← hSameΩ]; exact hadm1.hint_scat ν
        have ha1 : Integrable (fun x => sys1.κ ν x * ∫ Ω : S2, ((u1 ν).val x Ω - θ1.val x) ^ 2 ∂sphereSurf)
            (volume.restrict sys2.Ω) := by rw [← hSameΩ]; exact hadm1.hint_abs ν
        rw [hSameΩ, ← integral_add (hint_scat2 ν) (hint_abs2 ν), ← integral_add hs1 ha1]
        exact integral_mono ((hint_scat2 ν).add (hint_abs2 ν)) (hs1.add ha1) (fun x => hbulk_le ν x)
      linarith
    have hint_freq2 : Integrable (fun ν => sys2.w ν * sys2.EradFreq θ1 (u1 ν) (v2 ν) ν) sys2.μF := by
      have h1 : Integrable (fun ν => sys2.w ν * sys1.EradFreq θ1 (u1 ν) (v1 ν) ν) sys2.μF := by
        rw [← hSameF, ← hSamew]; exact hadm1.hint_freq
      refine h1.mono' hm_freq2 (ae_of_all _ fun ν => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sys2.w_pos ν).le (hEradFreq_nonneg ν))]
      exact mul_le_mul_of_nonneg_left (hEradFreq_le ν) (sys2.w_pos ν).le
    have hadm2 : sys2.PrimalAdmissible θ1 u1 v2 := {
      hθ := by rw [← hSameH1bc]; exact hadm1.hθ
      hu := fun ν => by rw [← hSameW]; exact hadm1.hu ν
      heven := hadm1.heven
      heven_tr := hadm1.heven_tr
      hodd_stream := hadm1.hodd_stream
      hspec := fun ν b hb Ω => by
        rw [← hSamerefl]; exact hadm1.hspec ν b (by rwa [hSameΓspec]) Ω
      hv_odd := fun ν x Ω => by
        dsimp only [v2]
        split_ifs with hβ
        · exact sys2.CsqrtM_odd ν x _ (hwSpec ν x hβ).1 (hwSpec ν x hβ).2.1 Ω
        · simp
      hv_void := fun ν x _ Ω hβ0 => by
        dsimp only [v2]
        rw [if_neg (by linarith)]
      hsqrt := fun ν x hx Ω => by
        have hx1 : x ∈ sys1.Ω := by rwa [hSameΩ]
        dsimp only [v2]
        by_cases hβ : 0 < sys2.β ν x
        · have h1 : (fun ω => if 0 < sys2.β ν x then sys2.CsqrtM ν x (wChoice ν x) ω else 0) =
              sys2.CsqrtM ν x (wChoice ν x) := by funext ω; simp [hβ]
          rw [h1, sys2.CsqrtM_sq_apply ν x _ (hwSpec ν x hβ).1 (hwSpec ν x hβ).2.1 Ω]
          exact (hwSpec ν x hβ).2.2.1 Ω
        · have hβ0 : sys2.β ν x = 0 := le_antisymm (not_lt.mp hβ) (add_nonneg (sys2.κ_nonneg ν x) (sys2.σs_nonneg ν x))
          have hβ1 : sys1.β ν x = 0 := by rw [hSameβ]; exact hβ0
          rw [sys2.CsqrtM_zero_void ν x _ Ω hβ0, ← hadm1.hsqrt ν x hx1 Ω, sys1.CsqrtM_zero_void ν x _ Ω hβ1]
      hint_cond := by rw [← hSameΩ, ← hSamekc]; exact hadm1.hint_cond
      hint_freq := hint_freq2
      hint_v := hint_v2
      hint_scat := hint_scat2
      hint_abs := hint_abs2
      hint_ang := fun ν x => by
        refine ⟨?_, (hadm1.hint_ang ν x).2⟩
        dsimp only [v2]
        split_ifs with hβ
        · exact (sys2.CsqrtM_L2 ν x _ (hwSpec ν x hβ).1).2
        · simp [integrable_zero]
      hL2_u := hadm1.hL2_u
      hL2_v := fun ν x => by
        dsimp only [v2]
        split_ifs with hβ
        · exact sys2.CsqrtM_L2 ν x _ (hwSpec ν x hβ).1
        · exact isL2S2_const 0
      hint_scat_ang := fun ν x => by
        have hPeq : sys2.Pscat ν x ((u1 ν).val x) = sys1.Pscat ν x ((u1 ν).val x) := by
          funext Ω; simp [CoupledLinearSystem.Pscat, hSameΦ]
        rw [hPeq, ← hSameΦ]
        exact hadm1.hint_scat_ang ν x
      hint_hemi := fun ν b hb => by
        have hb1 : b ∈ sys1.ΓD ∪ sys1.Γ0diff := by
          simpa [CoupledLinearSystem.ΓD, hSameΓH, hSameΓC, hSameΓdiff] using hb
        rw [← hSamenorm]
        exact hadm1.hint_hemi ν b hb1
      hint_wall := fun ν => by
        have hw := hadm1.hint_wall ν
        simpa [CoupledLinearSystem.ΓD, hSameΓH, hSameΓC, hSameΓdiff, hSameB, hSameεw, hSamenorm, hSameθw] using hw
    }
    calc G2 ≤ sys2.JP θ1 u1 v2 := hG2 θ1 u1 v2 hadm2
      _ ≤ sys1.JP θ1 u1 v1 := by
        unfold CoupledLinearSystem.JP CoupledLinearSystem.Econd CoupledLinearSystem.EradCoup
        rw [hSameΩ, hSamekc, hSameF, hSamew]
        refine add_le_add le_rfl ?_
        refine integral_mono hint_freq2 (by rw [← hSameF, ← hSamew]; exact hadm1.hint_freq) ?_
        intro ν
        exact mul_le_mul_of_nonneg_left (hEradFreq_le ν) (sys2.w_pos ν).le
  · intro βtr κ g1 gℓ _ hκ _ hg1
    have h1 : 0 < 1 - g1 := sub_pos.mpr hg1
    constructor
    · intro hle
      have hdiv : (gℓ - g1) / (1 - g1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) h1.le
      nlinarith
    · intro hge
      have hdiv : 0 ≤ (gℓ - g1) / (1 - g1) := div_nonneg (sub_nonneg.mpr hge) h1.le
      nlinarith

private lemma integral_eq_zero_of_nonneg_cont {a b : ℝ} (hab : a < b) {h : ℝ → ℝ}
    (hc : ContinuousOn h (Icc a b)) (hnn : ∀ x ∈ Icc a b, 0 ≤ h x)
    (hz : ∫ x in a..b, h x = 0) :
    ∀ x ∈ Icc a b, h x = 0 := by
  intro x hx
  by_contra hne
  have hpos : 0 < h x := lt_of_le_of_ne (hnn x hx) (Ne.symm hne)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hc x hx) (h x / 2) (half_pos hpos)
  let c := max a (x - δ / 2)
  let d := min b (x + δ / 2)
  have hcd : c < d := by
    dsimp [c, d]
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨hab, by linarith [hx.1]⟩, ⟨by linarith [hx.2], by linarith⟩⟩
  have hsub : Icc c d ⊆ Icc a b := by
    intro y hy
    exact ⟨le_trans (le_max_left _ _) hy.1, le_trans hy.2 (min_le_left _ _)⟩
  have hge_half : ∀ y ∈ Icc c d, h x / 2 ≤ h y := by
    intro y hy
    have hmem : y ∈ Icc a b := hsub hy
    have hdist : dist y x < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : x - δ / 2 ≤ y := le_trans (le_max_right _ _) hy.1
      have h2 : y ≤ x + δ / 2 := le_trans hy.2 (min_le_right _ _)
      constructor <;> linarith
    have hhy := hball hmem hdist
    rw [Real.dist_eq, abs_lt] at hhy
    linarith
  have hhint : ∀ u v, u ∈ Icc a b → v ∈ Icc a b → IntervalIntegrable h volume u v := by
    intro u v hu hv
    exact (hc.mono (uIcc_subset_Icc hu hv)).intervalIntegrable
  have hac : a ≤ c := le_max_left _ _
  have hdb : d ≤ b := min_le_left _ _
  have hc_mem : c ∈ Icc a b := ⟨hac, le_trans hcd.le hdb⟩
  have hd_mem : d ∈ Icc a b := ⟨le_trans hac hcd.le, hdb⟩
  have hsplit : (∫ y in a..b, h y) = (∫ y in a..c, h y) + (∫ y in c..d, h y) + (∫ y in d..b, h y) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hhint a c ⟨le_rfl, hab.le⟩ hc_mem) (hhint c d hc_mem hd_mem)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hhint a d ⟨le_rfl, hab.le⟩ hd_mem) (hhint d b hd_mem ⟨hab.le, le_rfl⟩)
    linarith
  have hI1 : 0 ≤ ∫ y in a..c, h y :=
    intervalIntegral.integral_nonneg hac (fun y hy => hnn y ⟨hy.1, le_trans hy.2 (le_trans hcd.le hdb)⟩)
  have hI3 : 0 ≤ ∫ y in d..b, h y :=
    intervalIntegral.integral_nonneg hdb (fun y hy => hnn y ⟨le_trans (le_trans hac hcd.le) hy.1, hy.2⟩)
  have hI2 : (h x / 2) * (d - c) ≤ ∫ y in c..d, h y := by
    have hcst : (∫ _y in c..d, h x / 2) = (h x / 2) * (d - c) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hcst]
    exact intervalIntegral.integral_mono_on hcd.le intervalIntegrable_const (hhint c d hc_mem hd_mem) hge_half
  have hpos_int : 0 < (h x / 2) * (d - c) := mul_pos (half_pos hpos) (sub_pos.mpr hcd)
  linarith

private lemma rpow_five_halves_eq {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((5 : ℝ) / 2) = (Real.sqrt x) ^ 5 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1; push_cast; ring

private lemma rpow_three_halves_eq {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = (Real.sqrt x) ^ 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1; push_cast; ring

private lemma hasDerivAt_rpow_five_halves (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun s : ℝ => s ^ ((5 : ℝ) / 2)) ((5 / 2 : ℝ) * t ^ ((3 : ℝ) / 2)) t := by
  have h := Real.hasDerivAt_rpow_const (x := t) (p := (5 : ℝ) / 2) (Or.inr (by norm_num))
  simpa [show (5 : ℝ) / 2 - 1 = (3 : ℝ) / 2 by norm_num] using h

private lemma grading_poly_identities (u v : ℝ) :
    (u ^ 5 - v ^ 5) ^ 2 - (u ^ 2 - v ^ 2) * ((u ^ 2) ^ 4 - (v ^ 2) ^ 4) =
      (u * v * (u ^ 3 - v ^ 3)) ^ 2 ∧
    25 * (u ^ 2 - v ^ 2) * ((u ^ 2) ^ 4 - (v ^ 2) ^ 4) - 16 * (u ^ 5 - v ^ 5) ^ 2 =
      (u - v) ^ 3 * (3 * u ^ 2 + 4 * u * v + 3 * v ^ 2) *
        (3 * (u ^ 5 - v ^ 5) + 5 * u * v * (u ^ 3 - v ^ 3)) := by
  constructor <;> ring

/-- **Theorem 3(b) (`thm:scattering`, eqs. `eq:grading_ineq`, `eq:qmin`):
Exact nonlinear 1D `T^{3/2}` graded-extinction floor and `10%` max gain.**
In a 1D gray Rosseland–Fourier slab `x ∈ [0, L]` with constant `k_c > 0`, `n > 0`, `σ > 0`,
`C¹` temperature `T` with `T(0) = T_H > T_C = T(L) ≥ 0`, continuous positive extinction `β_{tr} > 0`
on `[0, L]` with optical-depth budget `∫_0^L β_{tr}(x) dx = τ_0 > 0`, and
flux `q = -(k_c + 16 n² σ T³ / (3 β_{tr})) T' > 0`:
1. `eq:grading_ineq`: `(q τ_0 - (4n²σ/3)(T_H⁴ - T_C⁴)) (q L - k_c (T_H - T_C)) ≥ (64 n² σ k_c / 75) (T_H^{5/2} - T_C^{5/2})²`.
2. `eq:qmin`: `q ≥ q_min k_c n σ L τ_0 T_H T_C`, with equality iff `β_{tr}(x) = c_* T(x)^{3/2}`
   on `[0, L]`.
3. Explicit `C¹` inverse realization: `x(T)` is strictly decreasing on `[T_C, T_H]` with
   `x(T_H) = 0`, `x(T_C) = L`, and ODE derivative matching `q = q_min` with `β_{tr}(T) = c_* T^{3/2}`.
4. Strict improvement `q_min < q_unif` for all `k_c > 0, T_H > T_C ≥ 0`.
5. Global `10%` floor: `9 / 10 ≤ q_min / q_unif`, with equality iff `T_C = 0` and
   `k_c T_H / L = 4 n² σ T_H⁴ / (3 τ_0)`. -/
theorem thm3b_graded_extinction_floor
    {kc n σ L τ0 TH TC : ℝ}
    (hkc : 0 < kc) (hn : 0 < n) (hσ : 0 < σ) (hL : 0 < L) (hτ0 : 0 < τ0)
    (hTC : 0 ≤ TC) (hTC_lt : TC < TH) :
    -- (1)-(2) Universal lower bound directly in the spatial variable x ∈ [0, L]
    (∀ (q : ℝ) (T T' βx : ℝ → ℝ),
      0 < q →
      T 0 = TH → T L = TC →
      (∀ x ∈ Icc 0 L, 0 ≤ T x) →
      (∀ x ∈ Icc 0 L, HasDerivAt T (T' x) x) →
      ContinuousOn T' (Icc 0 L) →
      (∀ x ∈ Icc 0 L, 0 < βx x) →
      ContinuousOn βx (Icc 0 L) →
      (∫ x in (0 : ℝ)..L, βx x = τ0) →
      (∀ x ∈ Icc 0 L, q = -(kc + 16 * n ^ 2 * σ * (T x) ^ 3 / (3 * βx x)) * T' x) →
      (q * τ0 - (4 * n ^ 2 * σ / 3) * (TH ^ 4 - TC ^ 4)) * (q * L - kc * (TH - TC)) ≥
        (64 * n ^ 2 * σ * kc / 75) * (TH ^ ((5 : ℝ) / 2) - TC ^ ((5 : ℝ) / 2)) ^ 2 ∧
      qMin kc n σ L τ0 TH TC ≤ q ∧
      (q = qMin kc n σ L τ0 TH TC ↔
        ∀ x ∈ Icc 0 L, βx x = cStarGrading kc n σ L τ0 TH TC * (T x) ^ ((3 : ℝ) / 2))) ∧
    -- (3) Explicit C¹ inverse realization attaining q = qMin
    (let cstar := cStarGrading kc n σ L τ0 TH TC
     let qm := qMin kc n σ L τ0 TH TC
     let xOfT : ℝ → ℝ := fun T =>
       (1 / qm) * (kc * (TH - T) + (32 * n ^ 2 * σ / (15 * cstar)) *
         (TH ^ ((5 : ℝ) / 2) - T ^ ((5 : ℝ) / 2)))
     0 < cstar ∧ 0 < qm ∧ xOfT TH = 0 ∧ xOfT TC = L ∧
     StrictAntiOn xOfT (Icc TC TH) ∧
     (∀ T ∈ Ioo TC TH, HasDerivAt xOfT
       (-(1 / qm) * (kc + 16 * n ^ 2 * σ * T ^ 3 / (3 * (cstar * T ^ ((3 : ℝ) / 2))))) T)) ∧
    -- (4) Strict improvement over uniform extinction
    qMin kc n σ L τ0 TH TC < qUnif kc n σ L τ0 TH TC ∧
    -- (5) Exact global 10% floor qMin / qUnif ≥ 9/10 and equality iff T_C = 0 ∧ A = B
    (9 / 10 : ℝ) ≤ qMin kc n σ L τ0 TH TC / qUnif kc n σ L τ0 TH TC ∧
    (qMin kc n σ L τ0 TH TC / qUnif kc n σ L τ0 TH TC = 9 / 10 ↔
      TC = 0 ∧ kc * TH / L = 4 * n ^ 2 * σ * TH ^ 4 / (3 * τ0)) := by
  have hTH : 0 < TH := lt_of_le_of_lt hTC hTC_lt
  have hTH_sub : 0 < TH - TC := sub_pos.mpr hTC_lt
  have hTH4 : 0 < TH ^ 4 - TC ^ 4 :=
    sub_pos.mpr (pow_lt_pow_left₀ hTC_lt hTC (by norm_num : (4 : ℕ) ≠ 0))
  have hTH52 : 0 < TH ^ ((5 : ℝ) / 2) - TC ^ ((5 : ℝ) / 2) :=
    sub_pos.mpr (Real.rpow_lt_rpow hTC hTC_lt (by norm_num))
  let A := kc * (TH - TC) / L
  let B := 4 * n ^ 2 * σ * (TH ^ 4 - TC ^ 4) / (3 * τ0)
  let M := (64 * n ^ 2 * σ * kc / 75) * (TH ^ ((5 : ℝ) / 2) - TC ^ ((5 : ℝ) / 2)) ^ 2
  let D := (A - B) ^ 2 + (256 * n ^ 2 * σ * kc / (75 * L * τ0)) * (TH ^ ((5 : ℝ) / 2) - TC ^ ((5 : ℝ) / 2)) ^ 2
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hD_eq : D = (A - B) ^ 2 + 4 * M / (L * τ0) := by
    dsimp [D, M]; field_simp; ring
  have hD_pos : 0 < D := by rw [hD_eq]; positivity
  have hqm_def : qMin kc n σ L τ0 TH TC = (1 / 2) * (A + B + Real.sqrt D) := rfl
  have hqu_def : qUnif kc n σ L τ0 TH TC = A + B := rfl
  have hqm_pos : 0 < qMin kc n σ L τ0 TH TC := by
    rw [hqm_def]; have := Real.sqrt_pos.mpr hD_pos; positivity
  have hqm_gt_A : A < qMin kc n σ L τ0 TH TC := by
    rw [hqm_def]
    have hsq : |A - B| < Real.sqrt D := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by rw [hD_eq]; linarith [div_pos (mul_pos (by norm_num : (0:ℝ) < 4) hM) (mul_pos hL hτ0)])
    linarith [le_abs_self (A - B)]
  have hqm_gt_B : B < qMin kc n σ L τ0 TH TC := by
    rw [hqm_def]
    have hsq : |A - B| < Real.sqrt D := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by rw [hD_eq]; linarith [div_pos (mul_pos (by norm_num : (0:ℝ) < 4) hM) (mul_pos hL hτ0)])
    linarith [neg_le_abs (A - B)]
  have hqm_quad : (qMin kc n σ L τ0 TH TC - A) * (qMin kc n σ L τ0 TH TC - B) = M / (L * τ0) := by
    rw [hqm_def]
    have halg : ((1 / 2) * (A + B + Real.sqrt D) - A) * ((1 / 2) * (A + B + Real.sqrt D) - B) =
        ((Real.sqrt D) ^ 2 - (A - B) ^ 2) / 4 := by ring
    rw [halg, Real.sq_sqrt hD_pos.le, hD_eq]
    ring
  have hqm_quad_scaled :
      (qMin kc n σ L τ0 TH TC * τ0 - (4 * n ^ 2 * σ / 3) * (TH ^ 4 - TC ^ 4)) *
      (qMin kc n σ L τ0 TH TC * L - kc * (TH - TC)) = M := by
    have h1 : qMin kc n σ L τ0 TH TC * τ0 - (4 * n ^ 2 * σ / 3) * (TH ^ 4 - TC ^ 4) =
        τ0 * (qMin kc n σ L τ0 TH TC - B) := by dsimp [B]; field_simp
    have h2 : qMin kc n σ L τ0 TH TC * L - kc * (TH - TC) =
        L * (qMin kc n σ L τ0 TH TC - A) := by dsimp [A]; field_simp
    rw [h1, h2]
    have hmul : τ0 * (qMin kc n σ L τ0 TH TC - B) * (L * (qMin kc n σ L τ0 TH TC - A)) =
        L * τ0 * ((qMin kc n σ L τ0 TH TC - A) * (qMin kc n σ L τ0 TH TC - B)) := by ring
    rw [hmul, hqm_quad]
    field_simp [hL.ne', hτ0.ne']
  have hcstar_pos : 0 < cStarGrading kc n σ L τ0 TH TC := by
    unfold cStarGrading
    have hnum : 0 < qMin kc n σ L τ0 TH TC * τ0 - (4 * n ^ 2 * σ / 3) * (TH ^ 4 - TC ^ 4) := by
      have h1 : qMin kc n σ L τ0 TH TC * τ0 - (4 * n ^ 2 * σ / 3) * (TH ^ 4 - TC ^ 4) =
          τ0 * (qMin kc n σ L τ0 TH TC - B) := by dsimp [B]; field_simp
      rw [h1]; exact mul_pos hτ0 (sub_pos.mpr hqm_gt_B)
    positivity
  let u := Real.sqrt TH
  let v := Real.sqrt TC
  have hu : 0 < u := Real.sqrt_pos.mpr hTH
  have hv : 0 ≤ v := Real.sqrt_nonneg TC
  have hvu : v < u := Real.sqrt_lt_sqrt hTC hTC_lt
  have hu2 : TH = u ^ 2 := (Real.sq_sqrt hTH.le).symm
  have hv2 : TC = v ^ 2 := (Real.sq_sqrt hTC).symm
  have hTH5 : TH ^ ((5 : ℝ) / 2) = u ^ 5 := rpow_five_halves_eq hTH.le
  have hTC5 : TC ^ ((5 : ℝ) / 2) = v ^ 5 := rpow_five_halves_eq hTC
  obtain ⟨hpoly1, hpoly2⟩ := grading_poly_identities u v
  have hM_lt_AB : M / (L * τ0) < A * B := by
    have hdiff : A * B - M / (L * τ0) =
        (4 * n ^ 2 * σ * kc / (75 * L * τ0)) *
          (25 * (u ^ 2 - v ^ 2) * ((u ^ 2) ^ 4 - (v ^ 2) ^ 4) - 16 * (u ^ 5 - v ^ 5) ^ 2) := by
      dsimp [A, B, M]
      rw [hTH5, hTC5, hu2, hv2]
      field_simp; ring
    rw [← sub_pos, hdiff, hpoly2]
    have h1 : 0 < u - v := sub_pos.mpr hvu
    have h2 : 0 < 3 * u ^ 2 + 4 * u * v + 3 * v ^ 2 := by nlinarith only [hu, hv]
    have h3 : 0 < u ^ 5 - v ^ 5 := sub_pos.mpr (pow_lt_pow_left₀ hvu hv (by norm_num))
    have h4 : 0 ≤ u ^ 3 - v ^ 3 := sub_nonneg.mpr (pow_le_pow_left₀ hv hvu.le 3)
    have h5 : 0 < 3 * (u ^ 5 - v ^ 5) + 5 * u * v * (u ^ 3 - v ^ 3) := by
      have hprod : 0 ≤ u * v * (u ^ 3 - v ^ 3) := mul_nonneg (mul_nonneg hu.le hv) h4
      linarith only [h3, hprod]
    positivity
  have hpart4 : qMin kc n σ L τ0 TH TC < qUnif kc n σ L τ0 TH TC := by
    rw [hqm_def, hqu_def]
    have hsq : Real.sqrt D < A + B := by
      rw [Real.sqrt_lt' (add_pos hA hB), hD_eq]
      have h1 : (A - B) ^ 2 + 4 * (A * B) = (A + B) ^ 2 := by ring
      have h2 : 4 * M / (L * τ0) = 4 * (M / (L * τ0)) := by ring
      linarith only [hM_lt_AB, h1, h2]
    linarith only [hsq]
  have hpart5_diff : 25 * D - 16 * (A + B) ^ 2 =
      9 * (A - B) ^ 2 + (256 * n ^ 2 * σ * kc / (3 * L * τ0)) * (u * v * (u ^ 3 - v ^ 3)) ^ 2 := by
    rw [hD_eq]
    have h2 : 100 * (M / (L * τ0)) - 64 * (A * B) =
        (256 * n ^ 2 * σ * kc / (3 * L * τ0)) *
          ((u ^ 5 - v ^ 5) ^ 2 - (u ^ 2 - v ^ 2) * ((u ^ 2) ^ 4 - (v ^ 2) ^ 4)) := by
      dsimp [A, B, M]
      rw [hTH5, hTC5, hu2, hv2]
      field_simp; ring
    rw [hpoly1] at h2
    have h3 : 25 * ((A - B) ^ 2 + 4 * M / (L * τ0)) - 16 * (A + B) ^ 2 =
        9 * (A - B) ^ 2 + (100 * (M / (L * τ0)) - 64 * (A * B)) := by ring
    linarith only [h2, h3]
  have hpart5_ge : (9 / 10 : ℝ) ≤ qMin kc n σ L τ0 TH TC / qUnif kc n σ L τ0 TH TC := by
    rw [hqm_def, hqu_def, le_div_iff₀ (add_pos hA hB)]
    have h1 : (4 / 5 : ℝ) * (A + B) ≤ Real.sqrt D := by
      rw [Real.le_sqrt (by positivity) hD_pos.le]
      have hnn : 0 ≤ (256 * n ^ 2 * σ * kc / (3 * L * τ0)) * (u * v * (u ^ 3 - v ^ 3)) ^ 2 := by positivity
      have hsqAB : 0 ≤ (A - B) ^ 2 := sq_nonneg _
      have halg : ((4 / 5 : ℝ) * (A + B)) ^ 2 = (16 / 25 : ℝ) * (A + B) ^ 2 := by ring
      rw [halg]
      linarith only [hsqAB, hnn, hpart5_diff]
    linarith only [h1]
  have hpart5_iff :
      qMin kc n σ L τ0 TH TC / qUnif kc n σ L τ0 TH TC = 9 / 10 ↔
        TC = 0 ∧ kc * TH / L = 4 * n ^ 2 * σ * TH ^ 4 / (3 * τ0) := by
    rw [hqm_def, hqu_def, div_eq_iff (add_pos hA hB).ne']
    constructor
    · intro heq
      have hsqrt : Real.sqrt D = (4 / 5 : ℝ) * (A + B) := by linarith only [heq]
      have hsq : D = ((4 / 5 : ℝ) * (A + B)) ^ 2 := by
        rw [← Real.sq_sqrt hD_pos.le, hsqrt]
      have halg : 25 * ((4 / 5 : ℝ) * (A + B)) ^ 2 = 16 * (A + B) ^ 2 := by ring
      have hz : 9 * (A - B) ^ 2 + (256 * n ^ 2 * σ * kc / (3 * L * τ0)) * (u * v * (u ^ 3 - v ^ 3)) ^ 2 = 0 := by
        linarith only [hpart5_diff, hsq, halg]
      have hcoef : 0 < 256 * n ^ 2 * σ * kc / (3 * L * τ0) := by positivity
      have hnn1 : 0 ≤ (A - B) ^ 2 := sq_nonneg _
      have hnn2 : 0 ≤ (u * v * (u ^ 3 - v ^ 3)) ^ 2 := sq_nonneg _
      have hnn2' : 0 ≤ (256 * n ^ 2 * σ * kc / (3 * L * τ0)) * (u * v * (u ^ 3 - v ^ 3)) ^ 2 :=
        mul_nonneg hcoef.le hnn2
      have hAB0 : (A - B) ^ 2 = 0 := by linarith only [hz, hnn1, hnn2']
      have huv0' : (256 * n ^ 2 * σ * kc / (3 * L * τ0)) * (u * v * (u ^ 3 - v ^ 3)) ^ 2 = 0 := by
        linarith only [hz, hAB0]
      have huv0 : (u * v * (u ^ 3 - v ^ 3)) ^ 2 = 0 :=
        (mul_eq_zero.mp huv0').resolve_left hcoef.ne'
      have hAB : A = B := sub_eq_zero.mp (sq_eq_zero_iff.mp hAB0)
      have hprod : u * v * (u ^ 3 - v ^ 3) = 0 := sq_eq_zero_iff.mp huv0
      have hu3 : 0 < u ^ 3 - v ^ 3 := sub_pos.mpr (pow_lt_pow_left₀ hvu hv (by norm_num))
      have hv0 : v = 0 := by
        rcases mul_eq_zero.mp hprod with h1 | h2
        · rcases mul_eq_zero.mp h1 with h3 | h4
          · exact absurd h3 hu.ne'
          · exact h4
        · exact absurd h2 hu3.ne'
      have hTC0 : TC = 0 := by rw [hv2, hv0]; norm_num
      refine ⟨hTC0, ?_⟩
      simpa [A, B, hTC0] using hAB
    · rintro ⟨hTC0, hAB0⟩
      have hv0 : v = 0 := by dsimp [v]; simp [hTC0]
      have hAB : A = B := by simpa [A, B, hTC0] using hAB0
      have hsq : 25 * D = 16 * (A + B) ^ 2 := by
        have hdiff' := hpart5_diff
        rw [hAB, hv0] at hdiff'
        simp only [sub_self, mul_zero, zero_mul, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero] at hdiff'
        rw [hAB]
        linarith only [hdiff']
      have hsqrt : Real.sqrt D = (4 / 5 : ℝ) * (A + B) := by
        rw [Real.sqrt_eq_iff_eq_sq hD_pos.le (by positivity)]
        have halg : ((4 / 5 : ℝ) * (A + B)) ^ 2 = (16 / 25 : ℝ) * (A + B) ^ 2 := by ring
        rw [halg]; linarith only [hsq]
      linarith only [hsqrt]
  refine ⟨?_, ?_, hpart4, hpart5_ge, hpart5_iff⟩
  · -- Parts (1)-(2): Spatial Cauchy-Schwarz and equality characterization
    intro q T T' βx hq hT0 hTL hTnn hTd hT'c hβpos hβc hτ hode
    have hTc : ContinuousOn T (Icc 0 L) := fun x hx => (hTd x hx).continuousAt.continuousWithinAt
    have hT'_neg : ∀ x ∈ Icc 0 L, T' x < 0 := by
      intro x hx
      have hq' := hode x hx
      have hpos : 0 < kc + 16 * n ^ 2 * σ * (T x) ^ 3 / (3 * βx x) := by
        have h1 : 0 ≤ 16 * n ^ 2 * σ * (T x) ^ 3 / (3 * βx x) :=
          div_nonneg (by positivity [hTnn x hx]) (by positivity [hβpos x hx])
        linarith
      nlinarith
    have hnegT'_pos : ∀ x ∈ Icc 0 L, 0 < -T' x := fun x hx => neg_pos.mpr (hT'_neg x hx)
    have hFTC_T : ∫ x in (0 : ℝ)..L, (-T' x) = TH - TC := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x => -T x) (f' := fun x => -T' x)
        (fun x hx => (hTd x (by rwa [uIcc_of_le hL.le] at hx)).neg)
        (hT'c.neg.intervalIntegrable_of_Icc hL.le)
      rw [h, hT0, hTL]; ring
    have hFTC_T4 : ∫ x in (0 : ℝ)..L, (-(4 * n ^ 2 * σ / 3) * (4 * (T x) ^ 3 * T' x)) =
        (4 * n ^ 2 * σ / 3) * (TH ^ 4 - TC ^ 4) := by
      have hc : ContinuousOn (fun x => -(4 * n ^ 2 * σ / 3) * (4 * (T x) ^ 3 * T' x)) (Icc 0 L) :=
        continuousOn_const.mul ((continuousOn_const.mul (hTc.pow 3)).mul hT'c)
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x => -(4 * n ^ 2 * σ / 3) * (T x) ^ 4)
        (f' := fun x => -(4 * n ^ 2 * σ / 3) * (4 * (T x) ^ 3 * T' x))
        (fun x hx => by
          have hd := ((hTd x (by rwa [uIcc_of_le hL.le] at hx)).pow 4).const_mul (-(4 * n ^ 2 * σ / 3))
          exact hd.congr_deriv (by ring))
        (hc.intervalIntegrable_of_Icc hL.le)
      rw [h, hT0, hTL]; ring
    have hFTC_T52 : ∫ x in (0 : ℝ)..L, ((T x) ^ ((3 : ℝ) / 2) * (-T' x)) =
        (2 / 5 : ℝ) * (TH ^ ((5 : ℝ) / 2) - TC ^ ((5 : ℝ) / 2)) := by
      have hc : ContinuousOn (fun x => (T x) ^ ((3 : ℝ) / 2) * (-T' x)) (Icc 0 L) :=
        (hTc.rpow_const (fun x _ => Or.inr (by norm_num))).mul hT'c.neg
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x => -(2 / 5 : ℝ) * (T x) ^ ((5 : ℝ) / 2))
        (f' := fun x => (T x) ^ ((3 : ℝ) / 2) * (-T' x))
        (fun x hx => by
          have hx' : x ∈ Icc 0 L := by rwa [uIcc_of_le hL.le] at hx
          have hd := ((hasDerivAt_rpow_five_halves (T x) (hTnn x hx')).comp x (hTd x hx')).const_mul (-(2 / 5 : ℝ))
          exact hd.congr_deriv (by ring))
        (hc.intervalIntegrable_of_Icc hL.le)
      rw [h, hT0, hTL]; ring
    let f : ℝ → ℝ := fun x => Real.sqrt (kc * βx x * (-T' x))
    let g : ℝ → ℝ := fun x => Real.sqrt ((16 * n ^ 2 * σ / 3) * ((T x) ^ 3 / βx x) * (-T' x))
    have hf_cont : ContinuousOn f (Icc 0 L) :=
      ((continuousOn_const.mul hβc).mul hT'c.neg).sqrt
    have hg_cont : ContinuousOn g (Icc 0 L) :=
      ((continuousOn_const.mul ((hTc.pow 3).div hβc (fun x hx => (hβpos x hx).ne'))).mul hT'c.neg).sqrt
    have hf_sq : ∀ x ∈ Icc 0 L, (f x) ^ 2 = kc * βx x * (-T' x) := fun x hx =>
      Real.sq_sqrt (by positivity [hβpos x hx, hnegT'_pos x hx])
    have hg_sq : ∀ x ∈ Icc 0 L, (g x) ^ 2 = (16 * n ^ 2 * σ / 3) * ((T x) ^ 3 / βx x) * (-T' x) := fun x hx =>
      Real.sq_sqrt (by positivity [hTnn x hx, hβpos x hx, hnegT'_pos x hx])
    have hfg_eq : ∀ x ∈ Icc 0 L, f x * g x =
        Real.sqrt (16 * n ^ 2 * σ * kc / 3) * ((T x) ^ ((3 : ℝ) / 2) * (-T' x)) := by
      intro x hx
      dsimp only [f, g]
      rw [← Real.sqrt_mul (by positivity [hβpos x hx, hnegT'_pos x hx])]
      have hβne := (hβpos x hx).ne'
      have hprod : kc * βx x * -T' x * (16 * n ^ 2 * σ / 3 * (T x ^ 3 / βx x) * -T' x) =
          (16 * n ^ 2 * σ * kc / 3) * ((T x) ^ ((3 : ℝ) / 2) * (-T' x)) ^ 2 := by
        have hT3 : ((T x) ^ ((3 : ℝ) / 2)) ^ 2 = (T x) ^ 3 := by
          rw [rpow_three_halves_eq (hTnn x hx)]
          have hs := Real.sq_sqrt (hTnn x hx)
          calc ((Real.sqrt (T x)) ^ 3) ^ 2 = ((Real.sqrt (T x)) ^ 2) ^ 3 := by ring
            _ = (T x) ^ 3 := by rw [hs]
        rw [mul_pow, hT3]
        field_simp [hβne]
      rw [hprod, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (mul_nonneg (Real.rpow_nonneg (hTnn x hx) _) (hnegT'_pos x hx).le)]
    have hIf : ∫ x in (0 : ℝ)..L, (f x) ^ 2 = q * τ0 - (4 * n ^ 2 * σ / 3) * (TH ^ 4 - TC ^ 4) := by
      have hident : ∀ x ∈ Icc 0 L, (f x) ^ 2 =
          q * βx x - (-(4 * n ^ 2 * σ / 3) * (4 * (T x) ^ 3 * T' x)) := by
        intro x hx
        rw [hf_sq x hx, hode x hx]
        have hβne := (hβpos x hx).ne'
        field_simp [hβne]; ring
      have hc1 : ContinuousOn (fun x => q * βx x) (Icc 0 L) := continuousOn_const.mul hβc
      have hc2 : ContinuousOn (fun x => -(4 * n ^ 2 * σ / 3) * (4 * (T x) ^ 3 * T' x)) (Icc 0 L) :=
        continuousOn_const.mul ((continuousOn_const.mul (hTc.pow 3)).mul hT'c)
      rw [intervalIntegral.integral_congr (by rw [uIcc_of_le hL.le]; exact hident),
        intervalIntegral.integral_sub (hc1.intervalIntegrable_of_Icc hL.le) (hc2.intervalIntegrable_of_Icc hL.le),
        intervalIntegral.integral_const_mul, hτ, hFTC_T4]
    have hIg : ∫ x in (0 : ℝ)..L, (g x) ^ 2 = q * L - kc * (TH - TC) := by
      have hident : ∀ x ∈ Icc 0 L, (g x) ^ 2 = q - kc * (-T' x) := by
        intro x hx
        rw [hg_sq x hx, hode x hx]
        have hβne := (hβpos x hx).ne'
        field_simp [hβne]; ring
      have hcg : ContinuousOn (fun x => kc * (-T' x)) (Icc 0 L) := continuousOn_const.mul hT'c.neg
      rw [intervalIntegral.integral_congr (by rw [uIcc_of_le hL.le]; exact hident),
        intervalIntegral.integral_sub intervalIntegrable_const (hcg.intervalIntegrable_of_Icc hL.le),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hFTC_T, smul_eq_mul]
      ring
    have hIfg : ∫ x in (0 : ℝ)..L, f x * g x =
        Real.sqrt (16 * n ^ 2 * σ * kc / 3) * ((2 / 5 : ℝ) * (TH ^ ((5 : ℝ) / 2) - TC ^ ((5 : ℝ) / 2))) := by
      rw [intervalIntegral.integral_congr (by rw [uIcc_of_le hL.le]; exact hfg_eq),
        intervalIntegral.integral_const_mul, hFTC_T52]
    have hIfg_sq : (∫ x in (0 : ℝ)..L, f x * g x) ^ 2 = M := by
      rw [hIfg, mul_pow, Real.sq_sqrt (by positivity)]
      dsimp [M]; ring
    have hIf_pos : 0 < ∫ x in (0 : ℝ)..L, (f x) ^ 2 := by
      by_contra hle
      have h0 : ∫ x in (0 : ℝ)..L, (f x) ^ 2 = 0 :=
        le_antisymm (not_lt.mp hle) (intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _))
      have hz0 := integral_eq_zero_of_nonneg_cont hL (h := fun x => (f x) ^ 2) (hf_cont.pow 2) (fun _ _ => sq_nonneg _) h0 0 ⟨le_rfl, hL.le⟩
      rw [hf_sq 0 ⟨le_rfl, hL.le⟩] at hz0
      have hpos0 : 0 < kc * βx 0 * -T' 0 := by
        have h1 := hβpos 0 ⟨le_rfl, hL.le⟩
        have h2 := hnegT'_pos 0 ⟨le_rfl, hL.le⟩
        positivity
      linarith
    have hIg_nonneg : 0 ≤ ∫ x in (0 : ℝ)..L, (g x) ^ 2 :=
      intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)
    let lam := (∫ x in (0 : ℝ)..L, f x * g x) / (∫ x in (0 : ℝ)..L, (f x) ^ 2)
    have hCS_id : ∫ x in (0 : ℝ)..L, (lam * f x - g x) ^ 2 =
        (∫ x in (0 : ℝ)..L, (g x) ^ 2) - (∫ x in (0 : ℝ)..L, f x * g x) ^ 2 / (∫ x in (0 : ℝ)..L, (f x) ^ 2) := by
      have hexp : (fun x => (lam * f x - g x) ^ 2) =
          fun x => lam ^ 2 * (f x) ^ 2 - (2 * lam) * (f x * g x) + (g x) ^ 2 := by
        funext x; ring
      have hf2i : IntervalIntegrable (fun x => (f x) ^ 2) volume 0 L :=
        (hf_cont.pow 2).intervalIntegrable_of_Icc hL.le
      have hfgi : IntervalIntegrable (fun x => f x * g x) volume 0 L :=
        (hf_cont.mul hg_cont).intervalIntegrable_of_Icc hL.le
      have hg2i : IntervalIntegrable (fun x => (g x) ^ 2) volume 0 L :=
        (hg_cont.pow 2).intervalIntegrable_of_Icc hL.le
      have hsubi : IntervalIntegrable (fun x => lam ^ 2 * (f x) ^ 2 - (2 * lam) * (f x * g x)) volume 0 L :=
        (hf2i.const_mul (lam ^ 2)).sub (hfgi.const_mul (2 * lam))
      rw [hexp, intervalIntegral.integral_add hsubi hg2i,
        intervalIntegral.integral_sub (hf2i.const_mul (lam ^ 2)) (hfgi.const_mul (2 * lam)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      dsimp only [lam]
      field_simp [hIf_pos.ne']
      ring
    have hCS : M ≤ (q * τ0 - (4 * n ^ 2 * σ / 3) * (TH ^ 4 - TC ^ 4)) * (q * L - kc * (TH - TC)) := by
      have hnn : 0 ≤ ∫ x in (0 : ℝ)..L, (lam * f x - g x) ^ 2 :=
        intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)
      rw [hCS_id, hIfg_sq] at hnn
      have hdiv : M / (∫ x in (0 : ℝ)..L, (f x) ^ 2) ≤ ∫ x in (0 : ℝ)..L, (g x) ^ 2 := by linarith only [hnn]
      rw [div_le_iff₀ hIf_pos] at hdiv
      rw [← hIf, ← hIg]; linarith only [hdiv]
    have hq_ge : qMin kc n σ L τ0 TH TC ≤ q := by
      have h1 : 0 < q - B := by
        have h : τ0 * (q - B) = ∫ x in (0 : ℝ)..L, (f x) ^ 2 := by
          rw [hIf]; dsimp [B]; field_simp
        nlinarith only [h, hτ0, hIf_pos]
      have h2 : 0 ≤ q - A := by
        have h : L * (q - A) = ∫ x in (0 : ℝ)..L, (g x) ^ 2 := by
          rw [hIg]; dsimp [A]; field_simp
        nlinarith only [h, hL, hIg_nonneg]
      have hprod : M / (L * τ0) ≤ (q - A) * (q - B) := by
        rw [div_le_iff₀ (mul_pos hL hτ0)]
        have h1' : q * τ0 - (4 * n ^ 2 * σ / 3) * (TH ^ 4 - TC ^ 4) = τ0 * (q - B) := by
          dsimp [B]; field_simp
        have h2' : q * L - kc * (TH - TC) = L * (q - A) := by
          dsimp [A]; field_simp
        rw [h1', h2'] at hCS
        have halg : τ0 * (q - B) * (L * (q - A)) = (q - A) * (q - B) * (L * τ0) := by ring
        linarith only [hCS, halg]
      rw [hqm_def]
      have hsq : D ≤ (2 * q - (A + B)) ^ 2 := by
        rw [hD_eq]
        have halg : (2 * q - (A + B)) ^ 2 = (A - B) ^ 2 + 4 * ((q - A) * (q - B)) := by ring
        have hmul : 4 * M / (L * τ0) = 4 * (M / (L * τ0)) := by ring
        linarith only [hprod, halg, hmul]
      have hnonneg : 0 ≤ 2 * q - (A + B) := by linarith only [h1, h2]
      have hle : Real.sqrt D ≤ 2 * q - (A + B) := (Real.sqrt_le_iff).mpr ⟨hnonneg, hsq⟩
      linarith only [hle]
    refine ⟨hCS, hq_ge, ?_⟩
    constructor
    · intro hqeq
      have hzero : ∫ x in (0 : ℝ)..L, (lam * f x - g x) ^ 2 = 0 := by
        rw [hCS_id, hIfg_sq, hIf, hIg, hqeq]
        have hIf_ne : (qMin kc n σ L τ0 TH TC * τ0 - (4 * n ^ 2 * σ / 3) * (TH ^ 4 - TC ^ 4)) ≠ 0 := by
          rw [← hqeq, ← hIf]; exact hIf_pos.ne'
        rw [sub_eq_zero, eq_div_iff hIf_ne]
        linarith only [hqm_quad_scaled]
      have hfg_pt : ∀ x ∈ Icc 0 L, lam * f x = g x := by
        intro x hx
        have h0 := integral_eq_zero_of_nonneg_cont hL
          (h := fun x => (lam * f x - g x) ^ 2)
          (((continuousOn_const.mul hf_cont).sub hg_cont).pow 2)
          (fun _ _ => sq_nonneg _) hzero x hx
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
      intro x hx
      have hsq_pt : lam ^ 2 * (f x) ^ 2 = (g x) ^ 2 := by
        have h := congrArg (fun z : ℝ => z ^ 2) (hfg_pt x hx)
        simpa [mul_pow] using h
      rw [hf_sq x hx, hg_sq x hx] at hsq_pt
      have hT'_ne : -T' x ≠ 0 := (hnegT'_pos x hx).ne'
      have hβ_ne : βx x ≠ 0 := (hβpos x hx).ne'
      have hlam_sq : lam ^ 2 = M / (∫ x in (0 : ℝ)..L, (f x) ^ 2) ^ 2 := by
        dsimp only [lam]; rw [div_pow, hIfg_sq]
      have hβ_sq : (βx x) ^ 2 = (cStarGrading kc n σ L τ0 TH TC * (T x) ^ ((3 : ℝ) / 2)) ^ 2 := by
        have hT3 : ((T x) ^ ((3 : ℝ) / 2)) ^ 2 = (T x) ^ 3 := by
          rw [rpow_three_halves_eq (hTnn x hx)]
          have hs := Real.sq_sqrt (hTnn x hx)
          calc ((Real.sqrt (T x)) ^ 3) ^ 2 = ((Real.sqrt (T x)) ^ 2) ^ 3 := by ring
            _ = (T x) ^ 3 := by rw [hs]
        rw [mul_pow, hT3]
        have hcancel : lam ^ 2 * kc * βx x = (16 * n ^ 2 * σ / 3) * ((T x) ^ 3 / βx x) := by
          apply mul_right_cancel₀ hT'_ne
          calc lam ^ 2 * kc * βx x * (-T' x) = lam ^ 2 * (kc * βx x * (-T' x)) := by ring
            _ = (16 * n ^ 2 * σ / 3) * ((T x) ^ 3 / βx x) * (-T' x) := hsq_pt
        have h1 : lam ^ 2 * kc * (βx x) ^ 2 = (16 * n ^ 2 * σ / 3) * (T x) ^ 3 := by
          have h := congrArg (fun z : ℝ => z * βx x) hcancel
          field_simp [hβ_ne] at h ⊢
          linarith only [h]
        have h2 : lam ^ 2 * kc * (cStarGrading kc n σ L τ0 TH TC) ^ 2 = 16 * n ^ 2 * σ / 3 := by
          rw [hlam_sq, hIf, hqeq]
          unfold cStarGrading
          dsimp [M]
          set P := qMin kc n σ L τ0 TH TC * τ0 - 4 * n ^ 2 * σ / 3 * (TH ^ 4 - TC ^ 4)
          have hP_ne : P ≠ 0 := by dsimp [P]; rw [← hqeq, ← hIf]; exact hIf_pos.ne'
          field_simp [hP_ne, hkc.ne', hTH52.ne']
          ring
        have hlam_pos : 0 < lam ^ 2 * kc := by
          rw [hlam_sq]
          exact mul_pos (div_pos hM (sq_pos_of_pos hIf_pos)) hkc
        apply mul_left_cancel₀ hlam_pos.ne'
        rw [h1, ← mul_assoc, h2]
      have hnn_rhs : 0 ≤ cStarGrading kc n σ L τ0 TH TC * (T x) ^ ((3 : ℝ) / 2) :=
        mul_nonneg hcstar_pos.le (Real.rpow_nonneg (hTnn x hx) _)
      exact (sq_eq_sq₀ (hβpos x hx).le hnn_rhs).mp hβ_sq
    · intro hβeq
      have hIf_val : ∫ x in (0 : ℝ)..L, (f x) ^ 2 =
          qMin kc n σ L τ0 TH TC * τ0 - (4 * n ^ 2 * σ / 3) * (TH ^ 4 - TC ^ 4) := by
        have hident : ∀ x ∈ Icc 0 L, (f x) ^ 2 =
            (kc * cStarGrading kc n σ L τ0 TH TC) * ((T x) ^ ((3 : ℝ) / 2) * (-T' x)) := by
          intro x hx
          rw [hf_sq x hx, hβeq x hx]; ring
        rw [intervalIntegral.integral_congr (by rw [uIcc_of_le hL.le]; exact hident),
          intervalIntegral.integral_const_mul, hFTC_T52]
        unfold cStarGrading
        field_simp [hkc.ne', hTH52.ne']
      rw [hIf] at hIf_val
      apply mul_right_cancel₀ hτ0.ne'
      linarith only [hIf_val]
  · -- Part (3): Explicit C¹ inverse realization attaining q = qMin
    intro cstar qm xOfT
    have hcstar_eq : (32 * n ^ 2 * σ / (15 * cstar)) * (TH ^ ((5 : ℝ) / 2) - TC ^ ((5 : ℝ) / 2)) =
        qm * L - kc * (TH - TC) := by
      dsimp only [cstar, qm, cStarGrading]
      set P := qMin kc n σ L τ0 TH TC * τ0 - 4 * n ^ 2 * σ / 3 * (TH ^ 4 - TC ^ 4)
      have hP_pos : 0 < P := by
        have h1 : P = τ0 * (qMin kc n σ L τ0 TH TC - B) := by dsimp [P, B]; field_simp
        rw [h1]; exact mul_pos hτ0 (sub_pos.mpr hqm_gt_B)
      have hscaled : P * (qMin kc n σ L τ0 TH TC * L - kc * (TH - TC)) =
          (64 * n ^ 2 * σ * kc / 75) * (TH ^ ((5 : ℝ) / 2) - TC ^ ((5 : ℝ) / 2)) ^ 2 :=
        hqm_quad_scaled
      have hdiv : (32 * n ^ 2 * σ / (15 * (5 * P / (2 * kc * (TH ^ ((5 : ℝ) / 2) - TC ^ ((5 : ℝ) / 2)))))) *
          (TH ^ ((5 : ℝ) / 2) - TC ^ ((5 : ℝ) / 2)) =
          ((64 * n ^ 2 * σ * kc / 75) * (TH ^ ((5 : ℝ) / 2) - TC ^ ((5 : ℝ) / 2)) ^ 2) / P := by
        have hP_ne : P ≠ 0 := hP_pos.ne'
        have hD_ne : 2 * kc * (TH ^ ((5 : ℝ) / 2) - TC ^ ((5 : ℝ) / 2)) ≠ 0 := by positivity
        have h5_ne : (15 : ℝ) * (5 * P / (2 * kc * (TH ^ ((5 : ℝ) / 2) - TC ^ ((5 : ℝ) / 2)))) ≠ 0 := by positivity
        field_simp [hP_ne, hD_ne, h5_ne, hkc.ne', hTH52.ne']
        ring
      change (32 * n ^ 2 * σ / (15 * (5 * P / (2 * kc * (TH ^ ((5 : ℝ) / 2) - TC ^ ((5 : ℝ) / 2)))))) *
          (TH ^ ((5 : ℝ) / 2) - TC ^ ((5 : ℝ) / 2)) = qMin kc n σ L τ0 TH TC * L - kc * (TH - TC)
      rw [hdiv, ← hscaled, mul_div_cancel_left₀ _ hP_pos.ne']
    refine ⟨hcstar_pos, hqm_pos, ?_, ?_, ?_, ?_⟩
    · dsimp only [xOfT]
      simp only [sub_self, mul_zero, add_zero]
    · dsimp only [xOfT]
      rw [hcstar_eq]
      have hsum : kc * (TH - TC) + (qm * L - kc * (TH - TC)) = qm * L := by ring
      rw [hsum, one_div, ← mul_assoc, inv_mul_cancel₀ hqm_pos.ne', one_mul]
    · intro T1 hT1 T2 hT2 hlt
      dsimp only [xOfT]
      have h1 : T1 < T2 := hlt
      have h2 : T1 ^ ((5 : ℝ) / 2) < T2 ^ ((5 : ℝ) / 2) :=
        Real.rpow_lt_rpow (le_trans hTC hT1.1) hlt (by norm_num)
      have hc2 : 0 < 32 * n ^ 2 * σ / (15 * cstar) := by positivity
      have hinv : 0 < 1 / qm := by positivity
      have h3 : kc * (TH - T2) < kc * (TH - T1) := by nlinarith only [hkc, h1]
      have h4 : (32 * n ^ 2 * σ / (15 * cstar)) * (TH ^ ((5 : ℝ) / 2) - T2 ^ ((5 : ℝ) / 2)) <
          (32 * n ^ 2 * σ / (15 * cstar)) * (TH ^ ((5 : ℝ) / 2) - T1 ^ ((5 : ℝ) / 2)) := by
        nlinarith only [hc2, h2]
      exact mul_lt_mul_of_pos_left (add_lt_add h3 h4) hinv
    · intro T hT
      have hTpos : 0 < T := lt_of_le_of_lt hTC hT.1
      have hT32_pos : 0 < T ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hTpos _
      have hd1 : HasDerivAt (fun t : ℝ => kc * (TH - t)) (-kc) T := by
        simpa using ((hasDerivAt_id' T).const_sub TH).const_mul kc
      have hd2 : HasDerivAt (fun t : ℝ => (32 * n ^ 2 * σ / (15 * cstar)) *
          (TH ^ ((5 : ℝ) / 2) - t ^ ((5 : ℝ) / 2)))
          (-(32 * n ^ 2 * σ / (15 * cstar)) * ((5 / 2 : ℝ) * T ^ ((3 : ℝ) / 2))) T := by
        have h := ((hasDerivAt_rpow_five_halves T hTpos.le).const_sub (TH ^ ((5 : ℝ) / 2))).const_mul
          (32 * n ^ 2 * σ / (15 * cstar))
        convert h using 1; ring
      have hd := (hd1.add hd2).const_mul (1 / qm)
      convert hd using 1
      have hT3 : T ^ 3 / T ^ ((3 : ℝ) / 2) = T ^ ((3 : ℝ) / 2) := by
        rw [div_eq_iff hT32_pos.ne', ← Real.rpow_add hTpos]
        norm_num
      have h1 : 16 * n ^ 2 * σ * T ^ 3 / (3 * (cstar * T ^ ((3 : ℝ) / 2))) =
          (32 * n ^ 2 * σ / (15 * cstar)) * ((5 / 2 : ℝ) * T ^ ((3 : ℝ) / 2)) := by
        calc 16 * n ^ 2 * σ * T ^ 3 / (3 * (cstar * T ^ ((3 : ℝ) / 2)))
            = (16 * n ^ 2 * σ / (3 * cstar)) * (T ^ 3 / T ^ ((3 : ℝ) / 2)) := by
                field_simp [hcstar_pos.ne', hT32_pos.ne']
          _ = (16 * n ^ 2 * σ / (3 * cstar)) * T ^ ((3 : ℝ) / 2) := by rw [hT3]
          _ = (32 * n ^ 2 * σ / (15 * cstar)) * ((5 / 2 : ℝ) * T ^ ((3 : ℝ) / 2)) := by
                field_simp [hcstar_pos.ne']; ring
      rw [h1]; ring

end RadiativeConductiveFiveLaws
