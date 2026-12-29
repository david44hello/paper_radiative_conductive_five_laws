-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.Order.Basic

/-!
# Core Definitions for "Near Equilibrium, Conduction and Radiation Together Carry at Least Their
Sum and at Most Rosseland's Limit, in 3D at Every Optical Depth"

All definitions shared by the proof library and the standalone verification statements.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal Matrix

namespace RadiativeConductiveFiveLaws

/-! ## Section 1: 3D Geometry, Unit Sphere, Parity, and Legendre Polynomials -/

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere `S² ⊂ ℝ³` of propagation directions. -/
abbrev S2 : Type := Metric.sphere (0 : E3) 1

/-- Standard surface area measure `dΩ` on `S²` (total area `4π`). -/
def sphereSurf : Measure S2 := (volume : Measure E3).toSphere

/-- Square-integrable angular functions `L²(S²)`. -/
def IsL2S2 (f : S2 → ℝ) : Prop :=
  AEStronglyMeasurable f sphereSurf ∧ Integrable (fun Ω : S2 => (f Ω) ^ 2) sphereSurf

/-- Normalized solid-angle mean `⟨f⟩_Ω = (1 / 4π) ∫_{S²} f dΩ`. -/
def sphereMean (f : S2 → ℝ) : ℝ :=
  (1 / (4 * Real.pi)) * ∫ Ω : S2, f Ω ∂sphereSurf

/-- Outgoing hemisphere `{Ω ∈ S² : Ω · n > 0}` for outward unit normal `n`. -/
def hemiPlus (n : S2) : Set S2 :=
  {Ω : S2 | 0 < inner ℝ (Ω : E3) (n : E3)}

/-- Hemispherical Lambertian flux-weighted average `f̄_Γ = (1 / π) ∫_{Ω·n>0} (Ω·n) f dΩ`. -/
def lambertAvg (n : S2) (f : S2 → ℝ) : ℝ :=
  (1 / Real.pi) * ∫ Ω in hemiPlus n, inner ℝ (Ω : E3) (n : E3) * f Ω ∂sphereSurf

/-- Zero-mean hemispherical fluctuation `δf = f - f̄_Γ`. -/
def lambertFluct (n : S2) (f : S2 → ℝ) (Ω : S2) : ℝ :=
  f Ω - lambertAvg n f

/-- Specular reflection direction vector `Ω_R = Ω - 2 (Ω · n) n`. -/
def reflectVec (n Ω : S2) : E3 :=
  (Ω : E3) - (2 * inner ℝ (Ω : E3) (n : E3)) • (n : E3)

/-- Antipodal direction `-Ω ∈ S²`. -/
def negS2 (Ω : S2) : S2 :=
  ⟨-(Ω : E3), mem_sphere_zero_iff_norm.mpr (Eq.trans (norm_neg (Ω : E3)) (mem_sphere_zero_iff_norm.mp Ω.2))⟩

/-- Even and odd parity parts of an angular function on `S²`. -/
def evenAng (f : S2 → ℝ) (Ω : S2) : ℝ := (f Ω + f (negS2 Ω)) / 2
def oddAng (f : S2 → ℝ) (Ω : S2) : ℝ := (f Ω - f (negS2 Ω)) / 2

/-- Legendre polynomials `P_ℓ(t)` via Bonnet's three-term recursion. -/
def legendreP : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, t => t
  | n + 2, t =>
      ((2 * (n : ℝ) + 3) / ((n : ℝ) + 2)) * t * legendreP (n + 1) t -
        (((n : ℝ) + 1) / ((n : ℝ) + 2)) * legendreP n t

/-- Bilinear and quadratic forms of a `3 × 3` matrix on `E3`. -/
def matBilin (A : Matrix (Fin 3) (Fin 3) ℝ) (u v : E3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, u i * A i j * v j

def matQuad (A : Matrix (Fin 3) (Fin 3) ℝ) (u : E3) : ℝ :=
  matBilin A u u

/-- Action of a `3 × 3` matrix on a vector in `E3`. -/
def matApply (A : Matrix (Fin 3) (Fin 3) ℝ) (u : E3) : E3 :=
  WithLp.toLp 2 (fun i => ∑ j : Fin 3, A i j * u j)

/-! ## Section 2: Linearized 3D Coupled Radiative–Conductive System (Master Lemma 0) -/

/-- A Sobolev `H¹(Ω)` field represented by its bulk value, weak gradient, and boundary trace. -/
structure H1Field (Bdry : Type*) where
  val : E3 → ℝ
  grad : E3 → E3
  tr : Bdry → ℝ

/-- Pointwise difference of `H1Field`s. -/
def H1Field.sub {Bdry : Type*} (f g : H1Field Bdry) : H1Field Bdry where
  val x := f.val x - g.val x
  grad x := f.grad x - g.grad x
  tr b := f.tr b - g.tr b

/-- A transport `W(Ω × S²)` field represented by value, streaming derivative `Ω·∇u`, and trace. -/
structure WField (Bdry : Type*) where
  val : E3 → S2 → ℝ
  stream : E3 → S2 → ℝ
  tr : Bdry → S2 → ℝ

/-- Pointwise difference of `WField`s. -/
def WField.sub {Bdry : Type*} (f g : WField Bdry) : WField Bdry where
  val x Ω := f.val x Ω - g.val x Ω
  stream x Ω := f.stream x Ω - g.stream x Ω
  tr b Ω := f.tr b Ω - g.tr b Ω

/-- Even and odd parity parts of a `WField` (recall `Ω·∇(u^±) = (Ω·∇u)^∓`). -/
def WField.evenPart {Bdry : Type*} (f : WField Bdry) : WField Bdry where
  val x Ω := evenAng (f.val x) Ω
  stream x Ω := oddAng (f.stream x) Ω
  tr b Ω := evenAng (f.tr b) Ω

def WField.oddPart {Bdry : Type*} (f : WField Bdry) : WField Bdry where
  val x Ω := oddAng (f.val x) Ω
  stream x Ω := evenAng (f.stream x) Ω
  tr b Ω := oddAng (f.tr b) Ω

/-- Isotropic lifting of an `H1Field` into a `WField`: `(x, Ω) ↦ θ(x)`, `stream = Ω · ∇θ`. -/
def H1Field.toWField {Bdry : Type*} (θ : H1Field Bdry) : WField Bdry where
  val x _ := θ.val x
  stream x Ω := inner ℝ (Ω : E3) (θ.grad x)
  tr b _ := θ.tr b

/-- Standing hypotheses (H0) and classical PDE Green/Funk–Hecke structure (Evans 2010,
Cessenat 1984, Egger–Schlottbom 2012, Müller 1966) for the linearized 3D coupled system. -/
structure CoupledLinearSystem (Freq Bdry : Type*) [MeasurableSpace Freq] [MeasurableSpace Bdry] where
  /-- Bounded Lipschitz open domain `Ω ⊂ ℝ³`. -/
  Ω : Set E3
  measurableSet_Ω : MeasurableSet Ω
  /-- Frequency measure `dν` and strictly positive integrable Planck weight `w_ν`. -/
  μF : Measure Freq
  w : Freq → ℝ
  w_pos : ∀ ν, 0 < w ν
  w_integrable : Integrable (fun ν => Real.pi * w ν) μF
  w_tot_pos : 0 < ∫ ν, Real.pi * w ν ∂μF
  /-- Boundary surface measure and disjoint partition `∂Ω = Γ_H ∪ Γ_C ∪ Γ_{0,spec} ∪ Γ_{0,diff} ∪ Γ_{0,per}`. -/
  μB : Measure Bdry
  ΓH : Set Bdry
  ΓC : Set Bdry
  Γ0spec : Set Bdry
  Γ0diff : Set Bdry
  Γ0per : Set Bdry
  measurableSet_ΓH : MeasurableSet ΓH
  measurableSet_ΓC : MeasurableSet ΓC
  measurableSet_Γ0spec : MeasurableSet Γ0spec
  measurableSet_Γ0diff : MeasurableSet Γ0diff
  measurableSet_Γ0per : MeasurableSet Γ0per
  disjoint_HC : Disjoint ΓH ΓC
  disjoint_D_spec : Disjoint (ΓH ∪ ΓC) Γ0spec
  disjoint_D_diff : Disjoint (ΓH ∪ ΓC) Γ0diff
  disjoint_D_per : Disjoint (ΓH ∪ ΓC) Γ0per
  disjoint_spec_diff : Disjoint Γ0spec Γ0diff
  disjoint_spec_per : Disjoint Γ0spec Γ0per
  disjoint_diff_per : Disjoint Γ0diff Γ0per
  cover_Bdry : ΓH ∪ ΓC ∪ Γ0spec ∪ Γ0diff ∪ Γ0per = Set.univ
  /-- Outward unit normal `n : ∂Ω → S²` and specular reflection involution `Ω ↦ Ω_R`. -/
  normal : Bdry → S2
  reflDir : Bdry → S2 → S2
  reflDir_val : ∀ b Ω, (reflDir b Ω : E3) = reflectVec (normal b) Ω
  /-- Prescribed wall temperature `θ_w` (`1` on `Γ_H`, `0` on `Γ_C`). -/
  θw : Bdry → ℝ
  θw_H : ∀ b ∈ ΓH, θw b = 1
  θw_C : ∀ b ∈ ΓC, θw b = 0
  /-- Spectral wall emissivity `ε_{w,ν} ∈ [0, 1]`, measurable, zero on `Γ_{0,diff}`. -/
  εw : Freq → Bdry → ℝ
  εw_meas : ∀ ν, Measurable (εw ν)
  εw_mem : ∀ ν b, εw ν b ∈ Icc (0 : ℝ) 1
  εw_diff_zero : ∀ ν, ∀ b ∈ Γ0diff, εw ν b = 0
  /-- Uniformly elliptic symmetric conductivity tensor `k_c` and its pointwise inverse `k_c⁻¹`. -/
  kc : E3 → Matrix (Fin 3) (Fin 3) ℝ
  kcInv : E3 → Matrix (Fin 3) (Fin 3) ℝ
  kmin : ℝ
  kmax : ℝ
  kmin_pos : 0 < kmin
  kmin_le_kmax : kmin ≤ kmax
  kc_symm : ∀ x, (kc x).IsSymm
  kcInv_symm : ∀ x, (kcInv x).IsSymm
  kc_elliptic : ∀ x v, kmin * ‖v‖ ^ 2 ≤ matQuad (kc x) v ∧ matQuad (kc x) v ≤ kmax * ‖v‖ ^ 2
  kc_mul_inv : ∀ x, kc x * kcInv x = 1
  kcInv_mul : ∀ x, kcInv x * kc x = 1
  /-- Absorption `κ_ν ≥ 0`, scattering `σ_{s,ν} ≥ 0`, and normalized phase function `Φ_ν ≥ 0`. -/
  κ : Freq → E3 → ℝ
  σs : Freq → E3 → ℝ
  κ_nonneg : ∀ ν x, 0 ≤ κ ν x
  σs_nonneg : ∀ ν x, 0 ≤ σs ν x
  Φ : Freq → E3 → ℝ → ℝ
  Φ_nonneg : ∀ ν x, ∀ t ∈ Icc (-1 : ℝ) 1, 0 ≤ Φ ν x t
  Φ_norm : ∀ ν x, (1 / 2) * ∫ t in (-1 : ℝ)..1, Φ ν x t = 1
  /-- Symmetric PSD collision square roots `C_{ν,±}^{1/2}` on `L²(S²)` (Funk–Hecke / spectral theorem, Müller 1966). -/
  CsqrtP : Freq → E3 → (S2 → ℝ) → (S2 → ℝ)
  CsqrtM : Freq → E3 → (S2 → ℝ) → (S2 → ℝ)
  CsqrtP_L2 : ∀ ν x f, IsL2S2 f → IsL2S2 (CsqrtP ν x f)
  CsqrtM_L2 : ∀ ν x f, IsL2S2 f → IsL2S2 (CsqrtM ν x f)
  CsqrtP_sub : ∀ ν x f g, IsL2S2 f → IsL2S2 g → ∀ Ω,
    CsqrtP ν x (fun ω => f ω - g ω) Ω = CsqrtP ν x f Ω - CsqrtP ν x g Ω
  CsqrtM_sub : ∀ ν x f g, IsL2S2 f → IsL2S2 g → ∀ Ω,
    CsqrtM ν x (fun ω => f ω - g ω) Ω = CsqrtM ν x f Ω - CsqrtM ν x g Ω
  CsqrtM_smul : ∀ ν x (c : ℝ) (f : S2 → ℝ), IsL2S2 f → ∀ Ω,
    CsqrtM ν x (fun ω => c * f ω) Ω = c * CsqrtM ν x f Ω
  CsqrtM_odd : ∀ ν x (f : S2 → ℝ), IsL2S2 f → (∀ ω, f (negS2 ω) = -f ω) → ∀ Ω,
    CsqrtM ν x f (negS2 Ω) = -CsqrtM ν x f Ω
  CsqrtM_ae_zero : ∀ ν x (f : S2 → ℝ), IsL2S2 f → (∀ᵐ ω ∂sphereSurf, f ω = 0) →
    ∀ᵐ Ω ∂sphereSurf, CsqrtM ν x f Ω = 0
  CsqrtP_zero_void : ∀ ν x f Ω, κ ν x + σs ν x = 0 → CsqrtP ν x f Ω = 0
  CsqrtM_zero_void : ∀ ν x f Ω, κ ν x + σs ν x = 0 → CsqrtM ν x f Ω = 0
  CsqrtP_symm : ∀ ν x f g, IsL2S2 f → IsL2S2 g →
    ∫ Ω : S2, CsqrtP ν x f Ω * g Ω ∂sphereSurf = ∫ Ω : S2, f Ω * CsqrtP ν x g Ω ∂sphereSurf
  CsqrtM_symm : ∀ ν x f g, IsL2S2 f → IsL2S2 g →
    ∫ Ω : S2, CsqrtM ν x f Ω * g Ω ∂sphereSurf = ∫ Ω : S2, f Ω * CsqrtM ν x g Ω ∂sphereSurf
  /-- Funk–Hecke square identity `⟨C_{ν,±}^{1/2} f, C_{ν,±}^{1/2} g⟩_{S²} = ⟨f, C_{ν,±} g⟩_{S²}`
  and action on `L²_±(S²)` and `ℓ = 0, 1` harmonics. -/
  CsqrtP_sq : ∀ ν x f g, IsL2S2 f → IsL2S2 g →
    (∀ Ω, f (negS2 Ω) = f Ω) → (∀ Ω, g (negS2 Ω) = g Ω) →
    ∫ Ω : S2, CsqrtP ν x f Ω * CsqrtP ν x g Ω ∂sphereSurf =
      κ ν x * ∫ Ω : S2, f Ω * g Ω ∂sphereSurf +
        σs ν x * ∫ Ω : S2, f Ω * (g Ω - (1 / (4 * Real.pi)) *
          ∫ Ω' : S2, Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * g Ω' ∂sphereSurf) ∂sphereSurf
  CsqrtM_sq : ∀ ν x f g, IsL2S2 f → IsL2S2 g →
    (∀ Ω, f (negS2 Ω) = -f Ω) → (∀ Ω, g (negS2 Ω) = -g Ω) →
    ∫ Ω : S2, CsqrtM ν x f Ω * CsqrtM ν x g Ω ∂sphereSurf =
      κ ν x * ∫ Ω : S2, f Ω * g Ω ∂sphereSurf +
        σs ν x * ∫ Ω : S2, f Ω * (g Ω - (1 / (4 * Real.pi)) *
          ∫ Ω' : S2, Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * g Ω' ∂sphereSurf) ∂sphereSurf
  CsqrtM_sq_apply : ∀ ν x f, IsL2S2 f →
    (∀ ω, f (negS2 ω) = -f ω) → ∀ Ω,
    CsqrtM ν x (CsqrtM ν x f) Ω =
      κ ν x * f Ω + σs ν x * (f Ω - (1 / (4 * Real.pi)) *
        ∫ Ω' : S2, Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * f Ω' ∂sphereSurf)
  CsqrtP_sq_apply : ∀ ν x f, IsL2S2 f →
    (∀ ω, f (negS2 ω) = f ω) → ∀ Ω,
    CsqrtP ν x (CsqrtP ν x f) Ω =
      κ ν x * f Ω + σs ν x * (f Ω - (1 / (4 * Real.pi)) *
        ∫ Ω' : S2, Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * f Ω' ∂sphereSurf)
  /-- Funk–Hecke `ℓ = 0` invariance `(P_{ν,+} 1) = 1`, symmetry, Markov positivity `I - P_ν ⪰ 0` on `L²(S²)`,
  and `ℓ = 1` eigenvalue `β_{tr,ν}` (Müller 1966). -/
  Pscat_const : ∀ ν x c Ω,
    (1 / (4 * Real.pi)) * ∫ Ω' : S2, Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * c ∂sphereSurf = c
  Pscat_symm : ∀ ν x (f g : S2 → ℝ), IsL2S2 f → IsL2S2 g →
    ∫ Ω : S2, f Ω * ((1 / (4 * Real.pi)) * ∫ Ω' : S2, Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * g Ω' ∂sphereSurf) ∂sphereSurf =
    ∫ Ω : S2, ((1 / (4 * Real.pi)) * ∫ Ω' : S2, Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * f Ω' ∂sphereSurf) * g Ω ∂sphereSurf
  I_sub_Pscat_nonneg : ∀ ν x (f : S2 → ℝ), IsL2S2 f →
    0 ≤ ∫ Ω : S2, f Ω * (f Ω - (1 / (4 * Real.pi)) * ∫ Ω' : S2, Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * f Ω' ∂sphereSurf) ∂sphereSurf
  Ccoll_dipole : ∀ ν x (a : E3) Ω,
    κ ν x * inner ℝ (Ω : E3) a +
      σs ν x * (inner ℝ (Ω : E3) a - (1 / (4 * Real.pi)) *
        ∫ Ω' : S2, Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * inner ℝ (Ω' : E3) a ∂sphereSurf) =
    (κ ν x + (1 - (1 / 2) * ∫ t in (-1 : ℝ)..1, Φ ν x t * legendreP 1 t) * σs ν x) *
      inner ℝ (Ω : E3) a
  /-- Affine Dirichlet space `H¹_{bc}(Ω)` and homogeneous test space `H¹_0(Ω; Γ_D)` (Evans 2010). -/
  IsH1bc : H1Field Bdry → Prop
  IsH10 : H1Field Bdry → Prop
  H1bc_tr : ∀ θ, IsH1bc θ → ∀ b ∈ ΓH ∪ ΓC, θ.tr b = θw b
  H10_tr : ∀ η, IsH10 η → ∀ b ∈ ΓH ∪ ΓC, η.tr b = 0
  H1bc_sub : ∀ θ₁ θ₂, IsH1bc θ₁ → IsH1bc θ₂ → IsH10 (H1Field.sub θ₁ θ₂)
  H1bc_int : ∀ θ, IsH1bc θ → Integrable (fun x => matQuad (kc x) (θ.grad x)) (volume.restrict Ω)
  H10_int : ∀ η, IsH10 η → Integrable (fun x => matQuad (kc x) (η.grad x)) (volume.restrict Ω)
  /-- Transport trace space `W(Ω × S²)` and Cessenat / Egger–Schlottbom Green identity. -/
  IsW : WField Bdry → Prop
  IsW_sub : ∀ f g, IsW f → IsW g → IsW (WField.sub f g)
  IsW_even : ∀ f, IsW f → IsW f.evenPart
  IsW_odd : ∀ f, IsW f → IsW f.oddPart
  IsW_liftH1 : ∀ θ, (IsH1bc θ ∨ IsH10 θ) → IsW θ.toWField
  /-- Transport Green identity (Cessenat 1984; Egger–Schlottbom 2012):
  `∫_Ω ∫_{S²} ((Ω·∇f) g + f (Ω·∇g)) = ∫_{∂Ω} ∫_{S²} (Ω·n) f g`, with periodic face cancellation. -/
  transport_green : ∀ f g, IsW f → IsW g →
    (∫ x in Ω, ∫ Ω : S2, (f.stream x Ω * g.val x Ω + f.val x Ω * g.stream x Ω) ∂sphereSurf) =
      ∫ b in ΓH ∪ ΓC ∪ Γ0spec ∪ Γ0diff,
        (∫ Ω : S2, inner ℝ (Ω : E3) (normal b : E3) * f.tr b Ω * g.tr b Ω ∂sphereSurf) ∂μB

namespace CoupledLinearSystem

variable {Freq Bdry : Type*} [MeasurableSpace Freq] [MeasurableSpace Bdry]
variable (S : CoupledLinearSystem Freq Bdry)

def ΓD : Set Bdry := S.ΓH ∪ S.ΓC
def β (ν : Freq) (x : E3) : ℝ := S.κ ν x + S.σs ν x
def gL (ℓ : ℕ) (ν : Freq) (x : E3) : ℝ := (1 / 2) * ∫ t in (-1 : ℝ)..1, S.Φ ν x t * legendreP ℓ t
def βtr (ν : Freq) (x : E3) : ℝ := S.κ ν x + (1 - S.gL 1 ν x) * S.σs ν x
def β2 (ν : Freq) (x : E3) : ℝ := S.κ ν x + (1 - S.gL 2 ν x) * S.σs ν x

def Pscat (ν : Freq) (x : E3) (f : S2 → ℝ) (Ω : S2) : ℝ :=
  (1 / (4 * Real.pi)) * ∫ Ω' : S2, S.Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * f Ω' ∂sphereSurf

def Ccoll (ν : Freq) (x : E3) (f : S2 → ℝ) (Ω : S2) : ℝ :=
  S.κ ν x * f Ω + S.σs ν x * (f Ω - S.Pscat ν x f Ω)

/-- Rosseland radiative conductivity `k_R(x) = ∫_F (4π w_ν) / (3 β_{tr,ν}(x)) dν`. -/
def kR (x : E3) : ℝ :=
  ∫ ν, (4 * Real.pi * S.w ν) / (3 * S.βtr ν x) ∂S.μF

/-- Conductive Dirichlet energy `E_cond[θ] = ∫_Ω ∇θ · k_c ∇θ dx`. -/
def Econd (θ : H1Field Bdry) : ℝ :=
  ∫ x in S.Ω, matQuad (S.kc x) (θ.grad x)

/-- Primal wall resistance functional `B_{wall,ν}[u⁺]` (eq. `eq:Bwall`). -/
def Bwall (ν : Freq) (u : WField Bdry) : ℝ :=
  (∫ b in S.ΓD,
      2 * Real.pi * (S.εw ν b / (2 - S.εw ν b)) *
        (lambertAvg (S.normal b) (u.tr b) - S.θw b) ^ 2 ∂S.μB) +
  (∫ b in S.ΓD ∪ S.Γ0diff,
      2 * ∫ Ω in hemiPlus (S.normal b),
        inner ℝ (Ω : E3) (S.normal b : E3) *
          (lambertFluct (S.normal b) (u.tr b) Ω) ^ 2 ∂sphereSurf ∂S.μB)

/-- Radiative-plus-coupling part of `J_P` at frequency `ν`. -/
def EradFreq (θ : H1Field Bdry) (u : WField Bdry) (v : E3 → S2 → ℝ) (ν : Freq) : ℝ :=
  (∫ x in S.Ω, ∫ Ω : S2, (v x Ω) ^ 2 ∂sphereSurf) +
  (∫ x in S.Ω, S.σs ν x *
      ∫ Ω : S2, u.val x Ω * (u.val x Ω - S.Pscat ν x (u.val x) Ω) ∂sphereSurf) +
  (∫ x in S.Ω, S.κ ν x * ∫ Ω : S2, (u.val x Ω - θ.val x) ^ 2 ∂sphereSurf) +
  S.Bwall ν u

/-- Total radiative-plus-coupling functional `E_{rad+coup}`. -/
def EradCoup (θ : H1Field Bdry) (u : Freq → WField Bdry) (v : Freq → E3 → S2 → ℝ) : ℝ :=
  ∫ ν, S.w ν * S.EradFreq θ (u ν) (v ν) ν ∂S.μF

/-- Convex nonnegative primal functional `J_P[θ, u⁺, v]` (eq. `eq:JP`). -/
def JP (θ : H1Field Bdry) (u : Freq → WField Bdry) (v : Freq → E3 → S2 → ℝ) : ℝ :=
  S.Econd θ + S.EradCoup θ u v

/-- Dual wall resistance functional `B^*_{wall,ν}[u⁻]` (eq. `eq:Bwall_star`). -/
def BwallStar (ν : Freq) (u : WField Bdry) : ℝ :=
  (∫ b in S.ΓD ∩ {b | 0 < S.εw ν b},
      2 * Real.pi * ((2 - S.εw ν b) / S.εw ν b) *
        (lambertAvg (S.normal b) (u.tr b)) ^ 2 ∂S.μB) +
  (∫ b in S.ΓD ∪ S.Γ0diff,
      2 * ∫ Ω in hemiPlus (S.normal b),
        inner ℝ (Ω : E3) (S.normal b : E3) *
          (lambertFluct (S.normal b) (u.tr b) Ω) ^ 2 ∂sphereSurf ∂S.μB)

/-- Dual dissipation functional `D[q_c, u⁻, r]` (eq. `eq:Ddual`). -/
def Ddual (qc : E3 → E3) (u : Freq → WField Bdry) (r : Freq → E3 → S2 → ℝ) : ℝ :=
  (∫ x in S.Ω, matQuad (S.kcInv x) (qc x)) +
  ∫ ν, S.w ν * (
    (∫ x in S.Ω, ∫ Ω : S2, (u ν).val x Ω * S.Ccoll ν x ((u ν).val x) Ω ∂sphereSurf) +
    (∫ x in S.Ω, ∫ Ω : S2, (r ν x Ω) ^ 2 ∂sphereSurf) +
    S.BwallStar ν (u ν)) ∂S.μF

/-- Weak total heat flux `Q[q_c, u⁻]` tested against `θ_bc ∈ H¹_{bc}(Ω)`. -/
def Qflux (θbc : H1Field Bdry) (qc : E3 → E3) (u : Freq → WField Bdry) : ℝ :=
  (∫ x in S.Ω, -inner ℝ (θbc.grad x) (qc x)) +
  ∫ ν, (S.w ν * ∫ x in S.Ω, (∫ Ω : S2,
    (-inner ℝ (Ω : E3) (θbc.grad x)) * (u ν).val x Ω ∂sphereSurf)) ∂S.μF

/-- Admissible primal triple `(θ̃, ũ⁺, ṽ) ∈ A_P` (Lemma 0(1)). -/
structure PrimalAdmissible (θ : H1Field Bdry) (u : Freq → WField Bdry)
    (v : Freq → E3 → S2 → ℝ) : Prop where
  hθ : S.IsH1bc θ
  hu : ∀ ν, S.IsW (u ν)
  heven : ∀ ν x Ω, (u ν).val x (negS2 Ω) = (u ν).val x Ω
  heven_tr : ∀ ν b Ω, (u ν).tr b (negS2 Ω) = (u ν).tr b Ω
  hodd_stream : ∀ ν x Ω, (u ν).stream x (negS2 Ω) = -(u ν).stream x Ω
  hspec : ∀ ν, ∀ b ∈ S.Γ0spec, ∀ Ω, (u ν).tr b (S.reflDir b Ω) = (u ν).tr b Ω
  hv_odd : ∀ ν x Ω, v ν x (negS2 Ω) = -v ν x Ω
  hv_void : ∀ ν, ∀ x ∈ S.Ω, ∀ Ω, S.β ν x = 0 → v ν x Ω = 0
  hsqrt : ∀ ν, ∀ x ∈ S.Ω, ∀ Ω, S.CsqrtM ν x (v ν x) Ω = (u ν).stream x Ω
  hint_cond : Integrable (fun x => matQuad (S.kc x) (θ.grad x)) (volume.restrict S.Ω)
  hint_freq : Integrable (fun ν => S.w ν * S.EradFreq θ (u ν) (v ν) ν) S.μF
  hint_v : ∀ ν, Integrable (fun x => ∫ Ω : S2, (v ν x Ω) ^ 2 ∂sphereSurf) (volume.restrict S.Ω)
  hint_scat : ∀ ν, Integrable (fun x => S.σs ν x *
    ∫ Ω : S2, (u ν).val x Ω * ((u ν).val x Ω - S.Pscat ν x ((u ν).val x) Ω) ∂sphereSurf)
    (volume.restrict S.Ω)
  hint_abs : ∀ ν, Integrable (fun x => S.κ ν x *
    ∫ Ω : S2, ((u ν).val x Ω - θ.val x) ^ 2 ∂sphereSurf) (volume.restrict S.Ω)
  hint_ang : ∀ ν x,
    Integrable (fun Ω : S2 => (v ν x Ω) ^ 2) sphereSurf ∧
    Integrable (fun Ω : S2 => ((u ν).val x Ω) ^ 2) sphereSurf
  hL2_u : ∀ ν x, IsL2S2 ((u ν).val x)
  hL2_v : ∀ ν x, IsL2S2 (v ν x)
  hint_scat_ang : ∀ ν x,
    Integrable (fun Ω : S2 => (u ν).val x Ω * ((u ν).val x Ω - S.Pscat ν x ((u ν).val x) Ω)) sphereSurf ∧
    (∀ Ω : S2, Integrable (fun Ω' : S2 => S.Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * (u ν).val x Ω') sphereSurf)
  hint_hemi : ∀ ν, ∀ b ∈ S.ΓD ∪ S.Γ0diff,
    Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (S.normal b : E3) * (u ν).tr b Ω)
      (sphereSurf.restrict (hemiPlus (S.normal b))) ∧
    Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (S.normal b : E3) *
      (lambertFluct (S.normal b) ((u ν).tr b) Ω) ^ 2)
      (sphereSurf.restrict (hemiPlus (S.normal b)))
  hint_wall : ∀ ν,
    Integrable (fun b => 2 * Real.pi * (S.εw ν b / (2 - S.εw ν b)) *
      (lambertAvg (S.normal b) ((u ν).tr b) - S.θw b) ^ 2) (S.μB.restrict S.ΓD) ∧
    Integrable (fun b => 2 * ∫ Ω in hemiPlus (S.normal b),
      inner ℝ (Ω : E3) (S.normal b : E3) *
        (lambertFluct (S.normal b) ((u ν).tr b) Ω) ^ 2 ∂sphereSurf)
      (S.μB.restrict (S.ΓD ∪ S.Γ0diff))

/-- Admissible dual tuple `(q_c, ũ⁻, r̃) ∈ A_D` (Lemma 0(2)). -/
structure DualAdmissible (qc : E3 → E3) (u : Freq → WField Bdry)
    (r : Freq → E3 → S2 → ℝ) : Prop where
  hu : ∀ ν, S.IsW (u ν)
  hodd : ∀ ν x Ω, (u ν).val x (negS2 Ω) = -(u ν).val x Ω
  hodd_tr : ∀ ν b Ω, (u ν).tr b (negS2 Ω) = -(u ν).tr b Ω
  heven_stream : ∀ ν x Ω, (u ν).stream x (negS2 Ω) = (u ν).stream x Ω
  hspec : ∀ ν, ∀ b ∈ S.Γ0spec, ∀ Ω, (u ν).tr b (S.reflDir b Ω) = (u ν).tr b Ω
  hmirror : ∀ ν, ∀ b ∈ (S.ΓD ∩ {b | S.εw ν b = 0}) ∪ S.Γ0diff,
    lambertAvg (S.normal b) ((u ν).tr b) = 0
  hr_even : ∀ ν x Ω, r ν x (negS2 Ω) = r ν x Ω
  hsqrt : ∀ ν, ∀ x ∈ S.Ω, ∀ Ω, S.CsqrtP ν x (r ν x) Ω = -(u ν).stream x Ω
  /-- Weak divergence-free and lateral-insulated condition: `∫_Ω q_tot · ∇φ = 0` for all `φ ∈ H¹_0`. -/
  hdiv : ∀ φ, S.IsH10 φ → S.Qflux φ qc u = 0
  hint_Qflux : ∀ θbc, S.IsH1bc θbc →
    Integrable (fun x => -inner ℝ (θbc.grad x) (qc x)) (volume.restrict S.Ω) ∧
    Integrable (fun ν => S.w ν * ∫ x in S.Ω, ∫ Ω : S2,
      (-inner ℝ (Ω : E3) (θbc.grad x)) * (u ν).val x Ω ∂sphereSurf) S.μF ∧
    (∀ ν, Integrable (fun x => ∫ Ω : S2,
      (-inner ℝ (Ω : E3) (θbc.grad x)) * (u ν).val x Ω ∂sphereSurf) (volume.restrict S.Ω) ∧
      ∀ x, Integrable (fun Ω : S2 => (-inner ℝ (Ω : E3) (θbc.grad x)) * (u ν).val x Ω) sphereSurf)
  hint_cond : Integrable (fun x => matQuad (S.kcInv x) (qc x)) (volume.restrict S.Ω)
  hint_freq : Integrable (fun ν => S.w ν * (
    (∫ x in S.Ω, ∫ Ω : S2, (u ν).val x Ω * S.Ccoll ν x ((u ν).val x) Ω ∂sphereSurf) +
    (∫ x in S.Ω, ∫ Ω : S2, (r ν x Ω) ^ 2 ∂sphereSurf) +
    S.BwallStar ν (u ν))) S.μF
  hint_coll : ∀ ν, Integrable (fun x => ∫ Ω : S2, (u ν).val x Ω * S.Ccoll ν x ((u ν).val x) Ω ∂sphereSurf)
    (volume.restrict S.Ω)
  hint_r : ∀ ν, Integrable (fun x => ∫ Ω : S2, (r ν x Ω) ^ 2 ∂sphereSurf) (volume.restrict S.Ω)
  hint_ang : ∀ ν x,
    Integrable (fun Ω : S2 => (r ν x Ω) ^ 2) sphereSurf ∧
    Integrable (fun Ω : S2 => (S.CsqrtM ν x ((u ν).val x) Ω) ^ 2) sphereSurf
  hL2_u : ∀ ν x, IsL2S2 ((u ν).val x)
  hL2_r : ∀ ν x, IsL2S2 (r ν x)
  hint_coll_ang : ∀ ν x,
    Integrable (fun Ω : S2 => (u ν).val x Ω * S.Ccoll ν x ((u ν).val x) Ω) sphereSurf ∧
    (∀ Ω : S2, Integrable (fun Ω' : S2 => S.Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * (u ν).val x Ω') sphereSurf)
  hint_hemi : ∀ ν, ∀ b ∈ S.ΓD ∪ S.Γ0diff,
    Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (S.normal b : E3) * (u ν).tr b Ω)
      (sphereSurf.restrict (hemiPlus (S.normal b))) ∧
    Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (S.normal b : E3) *
      (lambertFluct (S.normal b) ((u ν).tr b) Ω) ^ 2)
      (sphereSurf.restrict (hemiPlus (S.normal b)))
  hint_wall_star : ∀ ν,
    Integrable (fun b => 2 * Real.pi * ((2 - S.εw ν b) / S.εw ν b) *
      (lambertAvg (S.normal b) ((u ν).tr b)) ^ 2)
      (S.μB.restrict (S.ΓD ∩ {b | 0 < S.εw ν b})) ∧
    Integrable (fun b => 2 * ∫ Ω in hemiPlus (S.normal b),
      inner ℝ (Ω : E3) (S.normal b : E3) *
        (lambertFluct (S.normal b) ((u ν).tr b) Ω) ^ 2 ∂sphereSurf)
      (S.μB.restrict (S.ΓD ∪ S.Γ0diff))

/-- Weak solution `(θ, u_ν)` of the linearized coupled system (eqs. `eq:lin_energy`–`eq:lin_rte`). -/
structure WeakSolution (θ : H1Field Bdry) (u : Freq → WField Bdry) : Prop where
  hθ : S.IsH1bc θ
  hu : ∀ ν, S.IsW (u ν)
  /-- Weak form of the coupled energy equation `eq:lin_energy` against every `η ∈ H¹_0(Ω; Γ_D)`. -/
  energy_weak : ∀ η, S.IsH10 η →
    (∫ x in S.Ω, matBilin (S.kc x) (η.grad x) (θ.grad x)) +
    ∫ ν, (S.w ν * ∫ x in S.Ω, (S.κ ν x *
      ∫ Ω : S2, η.val x * (θ.val x - (u ν).val x Ω) ∂sphereSurf)) ∂S.μF = 0
  /-- Pointwise radiative transfer equation `eq:lin_rte`. -/
  rte : ∀ ν x Ω,
    (u ν).stream x Ω + S.Ccoll ν x ((u ν).val x) Ω = S.κ ν x * θ.val x
  /-- Diffuse wall boundary condition on `Γ_D ∪ Γ_{0,diff}` for incoming directions `Ω·n > 0`. -/
  bc_diffuse : ∀ ν, ∀ b ∈ S.ΓD ∪ S.Γ0diff, ∀ Ω ∈ hemiPlus (S.normal b),
    (u ν).tr b (negS2 Ω) = S.εw ν b * S.θw b +
      (1 - S.εw ν b) * lambertAvg (S.normal b) ((u ν).tr b)
  /-- Specular reflection on `Γ_{0,spec}`. -/
  bc_spec : ∀ ν, ∀ b ∈ S.Γ0spec, ∀ Ω,
    (u ν).tr b (S.reflDir b Ω) = (u ν).tr b Ω
  /-- Primal and dual admissibility of the physical solution fields. -/
  primal_adm : S.PrimalAdmissible θ (fun ν => (u ν).evenPart)
    (fun ν x Ω => -S.CsqrtM ν x ((u ν).oddPart.val x) Ω)
  dual_adm : S.DualAdmissible (fun x => -matApply (S.kc x) (θ.grad x))
    (fun ν => (u ν).oddPart)
    (fun ν x Ω => S.CsqrtP ν x (fun ω => (u ν).evenPart.val x ω - θ.val x) Ω)

/-- Total coupled conductance `G_coupled = Q[-k_c ∇θ, u⁻]` of a weak solution. -/
def Gcoupled (θ : H1Field Bdry) (u : Freq → WField Bdry) : ℝ :=
  S.Qflux θ (fun x => -matApply (S.kc x) (θ.grad x)) (fun ν => (u ν).oddPart)

/-- Zero-dissipation transport nullspace `N_0` (Lemma 0(1), a.e. formulation). -/
def InNullspace (h : Freq → WField Bdry) : Prop :=
  ∀ᵐ ν ∂S.μF,
    (∀ᵐ x ∂(volume.restrict S.Ω), ∀ᵐ Ω ∂sphereSurf, (h ν).stream x Ω = 0) ∧
    (∀ᵐ x ∂(volume.restrict S.Ω), S.σs ν x *
      ∫ Ω : S2, (h ν).val x Ω * ((h ν).val x Ω - S.Pscat ν x ((h ν).val x) Ω) ∂sphereSurf = 0) ∧
    (∀ᵐ b ∂(S.μB.restrict S.ΓD), S.εw ν b * lambertAvg (S.normal b) ((h ν).tr b) = 0) ∧
    (∀ᵐ b ∂(S.μB.restrict (S.ΓD ∪ S.Γ0diff)),
      ∫ Ω in hemiPlus (S.normal b), inner ℝ (Ω : E3) (S.normal b : E3) *
        (lambertFluct (S.normal b) ((h ν).tr b) Ω) ^ 2 ∂sphereSurf = 0)

/-- Pure-conduction conductance `G_cond = inf_{θ ∈ H¹_{bc}} E_cond[θ]`. -/
def Gcond : ℝ :=
  sInf {val : ℝ | ∃ θ : H1Field Bdry, S.IsH1bc θ ∧ val = S.Econd θ}

/-- Pure-radiation equilibrium conductance `G_{rad,eq}` (Theorem 1a). -/
def GradEq : ℝ :=
  sInf {val : ℝ | ∃ (θ : H1Field Bdry) (u : Freq → WField Bdry) (v : Freq → E3 → S2 → ℝ),
    S.PrimalAdmissible θ u v ∧ val = S.EradCoup θ u v}

/-- 3D Rosseland conductance `G^{3D}_{Rosseland}` (Theorem 1a). -/
def GRosseland : ℝ :=
  sInf {val : ℝ | ∃ θ : H1Field Bdry, S.IsH1bc θ ∧
    Integrable (fun x => matQuad (S.kc x) (θ.grad x) + S.kR x * ‖θ.grad x‖ ^ 2)
      (volume.restrict S.Ω) ∧
    val = ∫ x in S.Ω, (matQuad (S.kc x) (θ.grad x) + S.kR x * ‖θ.grad x‖ ^ 2)}

end CoupledLinearSystem

/-! ## Section 3: Closed-Form Homogeneous Gray Slab Enclosures (Theorem 1b) -/

/-- Gray Rosseland radiative conductivity `k_R = 16 n² σ T₀³ / (3 β_{tr})`. -/
def kR_gray (n σ T0 βtr : ℝ) : ℝ :=
  16 * n ^ 2 * σ * T0 ^ 3 / (3 * βtr)

/-- Boundary-layer decay wavenumber `γ_{BL} = √(3 κ β_{tr} (1 + k_R / k_c))` (eq. `eq:gamma_hw`). -/
def gammaBL (kc kR κ βtr : ℝ) : ℝ :=
  Real.sqrt (3 * κ * βtr * (1 + kR / kc))

/-- Dual decay wavenumber `γ_{dual} = γ_{BL} / √(1 + 4 κ / (5 β₂))` (eq. `eq:gamma_hw`). -/
def gammaDual (kc kR κ βtr β2 : ℝ) : ℝ :=
  gammaBL kc kR κ βtr / Real.sqrt (1 + 4 * κ / (5 * β2))

/-- Primal wall conductance coefficient `h_w = 8 n² σ T₀³ ε_w / (2 - ε_w)`. -/
def hwPrimal (n σ T0 εw : ℝ) : ℝ :=
  8 * n ^ 2 * σ * T0 ^ 3 * (εw / (2 - εw))

/-- Dual wall conductance coefficient `h_w^{dual}` (zero at `ε_w = 0`). -/
def hwDual (n σ T0 εw : ℝ) : ℝ :=
  if εw = 0 then 0 else 8 * n ^ 2 * σ * T0 ^ 3 / ((2 - εw) / εw + 1 / 8)

/-- Continuous extension of `z ↦ z coth z` with value `1` at `z = 0`. -/
def zCoth (z : ℝ) : ℝ :=
  if z = 0 then 1 else z * Real.cosh z / Real.sinh z

/-- Continuous extension of `z ↦ tanh z / z` with value `1` at `z = 0`. -/
def tanhDiv (z : ℝ) : ℝ :=
  if z = 0 then 1 else Real.tanh z / z

/-- Closed-form hyperbolic slab enclosure function `K(γ, h)` (eq. `eq:Kfunc`). -/
def Kfunc (kc kR L γ h : ℝ) : ℝ :=
  (kc + kR) / (1 + (kR / kc) / (zCoth (γ * L / 2) + (kc + kR) * h * L / (2 * kc * kR)))

/-- Streaming-kernel lower bound `k_c + 4 n² σ T₀³ L / (2/ε_w - 1 + τ_S)` (`k_c` at `ε_w = 0`). -/
def streamingLower (kc n σ T0 L εw τS : ℝ) : ℝ :=
  if εw = 0 then kc else kc + 4 * n ^ 2 * σ * T0 ^ 3 * L / (2 / εw - 1 + τS)

/-! ## Section 4: 3D Periodic Composites, Security Spheres, and Water-Filling (Theorem 2) -/

/-- Hashin–Shtrikman upper bound `k_{HS}^+(k_1, k_2, φ)` for 3D isotropic two-phase composites
(eq. `eq:HS_upper`). -/
def kHSUpper (k1 k2 φ : ℝ) : ℝ :=
  let kmax := max k1 k2
  let kmin := min k1 k2
  let fmax := if k1 ≤ k2 then φ else 1 - φ
  let fmin := 1 - fmax
  kmax + fmin * (kmin - kmax) / (1 + fmax * (kmin - kmax) / (3 * kmax))

/-- Coated-sphere superconducting-void benchmark `k_s (1 + 2φ) / (1 - φ)`. -/
def kHSCoatedVoid (ks φ : ℝ) : ℝ :=
  ks * (1 + 2 * φ) / (1 - φ)

/-- Harmonic shell trial function in a spherical security shell `r_m < ‖x - c‖ < R_m`
(Theorem 2b, eq. `eq:security_sphere`). -/
def securityShellTemp (L r R : ℝ) (c x : E3) : ℝ :=
  let ρ := (r / R) ^ 3
  let dist := ‖x - c‖
  if dist ≤ r then 1 - c 0 / L
  else if dist < R then
    1 - c 0 / L - ((dist - r ^ 3 / dist ^ 2) / (L * (1 - ρ))) * ((x 0 - c 0) / dist)
  else 1 - x 0 / L

/-- Analytic gradient of `securityShellTemp` inside the open shell `r < ‖x - c‖ < R`. -/
def securityShellGrad (L r R : ℝ) (c x : E3) : E3 :=
  let ρ := (r / R) ^ 3
  let d := x - c
  let dist := ‖d‖
  let e0 : E3 := EuclideanSpace.single 0 1
  (-(1 / (L * (1 - ρ)))) •
    ((1 - r ^ 3 / dist ^ 3) • e0 + (3 * r ^ 3 * (d 0) / dist ^ 5) • d)

/-- Rosseland conductivity functional `k_R[Δβ] = ∫_F 4π w_ν / (3 (β_{0,ν} + Δβ_ν)) dν`
for Theorem 2c water-filling opacifiers. -/
def kR_opacifier {Freq : Type*} [MeasurableSpace Freq] (μF : Measure Freq)
    (w β0 Δβ : Freq → ℝ) : ℝ :=
  ∫ ν, (4 * Real.pi * w ν) / (3 * (β0 ν + Δβ ν)) ∂μF

/-- Water-filling opacifier profile `Δβ^*_ν(λ) = max(0, λ √(w_ν / c_ν) - β_{0,ν})` (eq. `eq:waterfill`). -/
def waterFillProfile {Freq : Type*} (w c β0 : Freq → ℝ) (lam : ℝ) (ν : Freq) : ℝ :=
  max 0 (lam * Real.sqrt (w ν / c ν) - β0 ν)

/-! ## Section 5: 1D Nonlinear `T^{3/2}` Graded-Extinction Floor (Theorem 3b) -/

/-- Uniform-extinction Rosseland–Fourier slab flux `q_{unif}` (Theorem 3b). -/
def qUnif (kc n σ L τ0 TH TC : ℝ) : ℝ :=
  kc * (TH - TC) / L + 4 * n ^ 2 * σ * (TH ^ 4 - TC ^ 4) / (3 * τ0)

/-- Optimal graded-extinction Rosseland–Fourier slab flux `q_{min}` (eq. `eq:qmin`). -/
def qMin (kc n σ L τ0 TH TC : ℝ) : ℝ :=
  let A := kc * (TH - TC) / L
  let B := 4 * n ^ 2 * σ * (TH ^ 4 - TC ^ 4) / (3 * τ0)
  (1 / 2) * (A + B + Real.sqrt ((A - B) ^ 2 +
    (256 * n ^ 2 * σ * kc / (75 * L * τ0)) * (TH ^ ((5 : ℝ) / 2) - TC ^ ((5 : ℝ) / 2)) ^ 2))

/-- Optimal grading proportionality constant `c_*` in `β_{tr}^{opt}(x) = c_* T(x)^{3/2}`. -/
def cStarGrading (kc n σ L τ0 TH TC : ℝ) : ℝ :=
  5 * (qMin kc n σ L τ0 TH TC * τ0 - (4 * n ^ 2 * σ / 3) * (TH ^ 4 - TC ^ 4)) /
    (2 * kc * (TH ^ ((5 : ℝ) / 2) - TC ^ ((5 : ℝ) / 2)))

/-! ## Section 6: 3D Multi-Shield MLI Network Laws (Theorem 4) -/

/-- Embed an interior shield index `j : Fin N` into the `(N + 2)`-node network `{0, 1, ..., N+1}`. -/
def interiorNode {N : ℕ} (j : Fin N) : Fin (N + 2) :=
  ⟨j.val + 1, Nat.lt_trans (Nat.add_lt_add_right j.isLt 1) (Nat.lt_succ_self (N + 1))⟩

/-- Extend interior temperatures `θ_int : Fin N → ℝ` with terminal boundary values `θ_H, θ_C`. -/
def extendTemps {N : ℕ} (θH θC : ℝ) (θint : Fin N → ℝ) (i : Fin (N + 2)) : ℝ :=
  if h0 : i.val = 0 then θH
  else if hN : i.val = N + 1 then θC
  else θint ⟨i.val - 1,
    Nat.sub_lt_right_of_lt_add (Nat.pos_of_ne_zero h0)
      (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) hN)⟩

/-- Dirichlet network energy `E_g(θ) = ∑_{0 ≤ i < j ≤ N+1} g_{ij} (θ_i - θ_j)²`. -/
def mliEnergy {N : ℕ} (g : Fin (N + 2) → Fin (N + 2) → ℝ) (θ : Fin (N + 2) → ℝ) : ℝ :=
  ∑ i : Fin (N + 2), ∑ j : Fin (N + 2), if i < j then g i j * (θ i - θ j) ^ 2 else 0

/-- Grounded interior `N × N` Laplacian block `L_g` of symmetric edge conductances `g`. -/
def groundedLaplacian {N : ℕ} (g : Fin (N + 2) → Fin (N + 2) → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j =>
    if i = j then
      ∑ k : Fin (N + 2), if k ≠ interiorNode i then g (interiorNode i) k else 0
    else
      -g (interiorNode i) (interiorNode j)

/-- Anderson–Duffin parallel sum `A : B = A (A + B)⁻¹ B` of positive definite matrices. -/
def parallelSum {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  A * (A + B)⁻¹ * B

/-- Quadratic form `vᵀ M v` on `Fin N → ℝ`. -/
def vecQuad {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, v i * M i j * v j

/-- Decoupled linear network conductance `G(g) = min_{θ_0=1, θ_{N+1}=0} E_g(θ)`. -/
def mliCond {N : ℕ} (g : Fin (N + 2) → Fin (N + 2) → ℝ) : ℝ :=
  sInf {val : ℝ | ∃ θint : Fin N → ℝ, val = mliEnergy g (extendTemps 1 0 θint)}

/-- Nonlinear `T⁴` MLI network flux balance at terminals and interior shields (Theorem 4b). -/
def IsNonlinearMLISolution {N : ℕ} (gc gr : Fin (N + 2) → Fin (N + 2) → ℝ)
    (TH TC Q : ℝ) (T : Fin (N + 2) → ℝ) : Prop :=
  T 0 = TH ∧ T ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ = TC ∧ (∀ j, 0 ≤ T j) ∧
  (∑ i : Fin (N + 2), (gc 0 i * (T 0 - T i) + gr 0 i * (T 0 ^ 4 - T i ^ 4))) = Q ∧
  (∀ j : Fin N,
    ∑ i : Fin (N + 2),
      (gc (interiorNode j) i * (T (interiorNode j) - T i) +
       gr (interiorNode j) i * (T (interiorNode j) ^ 4 - T i ^ 4)) = 0)

/-! ## Section 7: Finite-`ΔT` Nonlinear `T⁴` Laws and Photon Entropy Radiance (Theorem 5) -/

/-- Shifted Bose–Einstein spectral photon entropy radiance `L_ν(I) = ∫_{I_C}^I ds / T_ν(s)`
(eq. `eq:Lnu_def`), where `T_ν` is the spectral brightness temperature inverse of `n_ν² B_ν`. -/
def photonEntropyRadiance (IC : ℝ) (Tbright : ℝ → ℝ) (I : ℝ) : ℝ :=
  ∫ s in IC..I, (Tbright s)⁻¹

/-- Conductive weight prefactor in Theorem 5a: `16 (T_H^{(5+α)/2} - T_C^{(5+α)/2})² / ((5+α)² T_ref^α (T_H⁴ - T_C⁴))`. -/
def thm5aWeight (α Tref TH TC : ℝ) : ℝ :=
  (16 / (5 + α) ^ 2) *
    ((TH ^ ((5 + α) / 2) - TC ^ ((5 + α) / 2)) ^ 2 / (Tref ^ α * (TH ^ 4 - TC ^ 4)))

/-- Non-gray 3D prism Eddington-pressure ceiling `C_{Edd}(T_H, T_C)` (eq. `eq:thm5b`). -/
def eddingtonCeiling {Freq : Type*} [MeasurableSpace Freq] (μF : Measure Freq)
    (L areaSigma TH TC : ℝ) (kcIntSigma : ℝ) (nIdx : Freq → ℝ) (B : Freq → ℝ → ℝ)
    (βtr : Freq → ℝ) : ℝ :=
  kcIntSigma / L +
    (4 * Real.pi * areaSigma / (3 * L)) *
      ∫ ν, nIdx ν ^ 2 * (B ν TH - B ν TC) / βtr ν ∂μF

/-- Three-term hemispherical wall entropy production `σ_{wall,ν}(b)` (Theorem 5c). -/
def wallEntropyProd (n : S2) (isDirichlet : Bool) (Tw : ℝ) (IC : ℝ) (Tbright : ℝ → ℝ)
    (Itr : S2 → ℝ) : ℝ :=
  (if isDirichlet then
      (1 / Tw) * ∫ Ω : S2, inner ℝ (Ω : E3) (n : E3) * Itr Ω ∂sphereSurf
    else 0) -
  ∫ Ω : S2, inner ℝ (Ω : E3) (n : E3) * photonEntropyRadiance IC Tbright (Itr Ω) ∂sphereSurf

/-! ## Section 8: Periodic 3D Cell, Opaque-Cavity, and Nonlinear `T⁴` Systems (Theorems 2a, 2b, 5) -/

/-- Periodic 3D unit-cell `Y = [0, 1]³` system for Theorem 2a (Loewner bounds and HS ceiling). -/
structure PeriodicCellSystem (Freq : Type*) [MeasurableSpace Freq] where
  Y : Set E3
  measurableSet_Y : MeasurableSet Y
  vol_Y : (volume Y).toReal = 1
  μF : Measure Freq
  w : Freq → ℝ
  w_pos : ∀ ν, 0 < w ν
  kc : E3 → Matrix (Fin 3) (Fin 3) ℝ
  kmin : ℝ
  kmax : ℝ
  kmin_pos : 0 < kmin
  kc_symm : ∀ y, (kc y).IsSymm
  kc_elliptic : ∀ y v, kmin * ‖v‖ ^ 2 ≤ matQuad (kc y) v ∧ matQuad (kc y) v ≤ kmax * ‖v‖ ^ 2
  κ : Freq → E3 → ℝ
  σs : Freq → E3 → ℝ
  κ_nonneg : ∀ ν y, 0 ≤ κ ν y
  σs_nonneg : ∀ ν y, 0 ≤ σs ν y
  βtr : Freq → E3 → ℝ
  βmin : ℝ
  βmin_pos : 0 < βmin
  βtr_ge : ∀ ν y, βmin ≤ βtr ν y
  kR : E3 → ℝ
  kR_def : ∀ y, kR y = ∫ ν, (4 * Real.pi * w ν) / (3 * βtr ν y) ∂μF
  kR_pos : ∀ y, 0 < kR y
  kR_bdd : ∃ M, ∀ y, kR y ≤ M
  /-- Periodic cell gradient space `H¹_per(Y)` (represented by `(val, grad)` with zero mean). -/
  IsH1per : (E3 → ℝ) → (E3 → E3) → Prop
  zero_mem_H1per : IsH1per (fun _ => 0) (fun _ => 0)
  /-- Cell radiative-plus-coupling functional `E_{rad+coup,Y}[w, u⁺, v; e]` (nonnegative,
  attaining the Rosseland value `∫_Y k_R |e + ∇w|²` at the LTE trial `u⁺ = w`). -/
  RadTrial : Type
  IsRadAdm : E3 → (E3 → ℝ) → (E3 → E3) → RadTrial → Prop
  EradCell : E3 → (E3 → ℝ) → RadTrial → ℝ
  EradCell_nonneg : ∀ e wVal t, IsRadAdm e wVal (fun _ => 0) t → 0 ≤ EradCell e wVal t
  EradCell_nonneg_all : ∀ e wVal wGrad t, IsRadAdm e wVal wGrad t → 0 ≤ EradCell e wVal t
  /-- LTE trial `u⁺ = w, v = C_-^{-1/2}(Ω·(e + ∇w))` evaluates `EradCell` to `∫_Y k_R ‖e + ∇w‖²`. -/
  lte_trial : ∀ e wVal wGrad, IsH1per wVal wGrad →
    ∃ t : RadTrial, IsRadAdm e wVal wGrad t ∧
      EradCell e wVal t = ∫ y in Y, kR y * ‖e + wGrad y‖ ^ 2
  /-- Integrability of cell energies on `Y`. -/
  int_cell : ∀ e wVal wGrad, IsH1per wVal wGrad →
    Integrable (fun y => matQuad (kc y) (e + wGrad y)) (volume.restrict Y) ∧
    Integrable (fun y => kR y * ‖e + wGrad y‖ ^ 2) (volume.restrict Y)

namespace PeriodicCellSystem

variable {Freq : Type*} [MeasurableSpace Freq] (P : PeriodicCellSystem Freq)

/-- Pure-conduction periodic homogenized quadratic form `e · K_hom(k_c) e`. -/
def KhomCondQuad (e : E3) : ℝ :=
  sInf {val : ℝ | ∃ wVal wGrad, P.IsH1per wVal wGrad ∧
    val = ∫ y in P.Y, matQuad (P.kc y) (e + wGrad y)}

/-- Pure-Rosseland periodic homogenized quadratic form `e · K_hom(k_R I) e`. -/
def KhomRadQuad (e : E3) : ℝ :=
  sInf {val : ℝ | ∃ wVal wGrad, P.IsH1per wVal wGrad ∧
    val = ∫ y in P.Y, P.kR y * ‖e + wGrad y‖ ^ 2}

/-- Combined Rosseland homogenized quadratic form `e · K_hom(k_c + k_R I) e`. -/
def KhomRossQuad (e : E3) : ℝ :=
  sInf {val : ℝ | ∃ wVal wGrad, P.IsH1per wVal wGrad ∧
    val = ∫ y in P.Y, (matQuad (P.kc y) (e + wGrad y) + P.kR y * ‖e + wGrad y‖ ^ 2)}

/-- Coupled periodic cell quadratic form `e · K_cell e`. -/
def KcellQuad (e : E3) : ℝ :=
  sInf {val : ℝ | ∃ wVal wGrad t, P.IsH1per wVal wGrad ∧ P.IsRadAdm e wVal wGrad t ∧
    val = (∫ y in P.Y, matQuad (P.kc y) (e + wGrad y)) + P.EradCell e wVal t}

/-- Pure-radiation equilibrium cell quadratic form `e · K_{rad,eq} e`. -/
def KradEqQuad (e : E3) : ℝ :=
  sInf {val : ℝ | ∃ wVal wGrad t, P.IsH1per wVal wGrad ∧ P.IsRadAdm e wVal wGrad t ∧
    val = P.EradCell e wVal t}

/-- Volume-averaged (Wiener) conductivity quadratic form `e · ⟨k_c + k_R I⟩_Y e`. -/
def KwienerQuad (e : E3) : ℝ :=
  ∫ y in P.Y, (matQuad (P.kc y) e + P.kR y * ‖e‖ ^ 2)

end PeriodicCellSystem

/-- Opaque solid matrix `Ω_solid` enclosing `M` mutually disjoint transparent cavities `V_m`
(Theorem 2b(ii)), with free streaming `Ω·∇u_ν = 0` inside each cavity and diffuse/specular walls. -/
structure OpaqueCavitySystem (Freq Bdry : Type*) [MeasurableSpace Freq] [MeasurableSpace Bdry] where
  Ωsolid : Set E3
  measurableSet_Ωsolid : MeasurableSet Ωsolid
  M : ℕ
  voidBdry : Fin M → Set Bdry
  voidDiff : Fin M → Set Bdry
  measurableSet_voidDiff : ∀ m, MeasurableSet (voidDiff m)
  voidSpec : Fin M → Set Bdry
  μF : Measure Freq
  w : Freq → ℝ
  w_pos : ∀ ν, 0 < w ν
  μB : Measure Bdry
  normal : Fin M → Bdry → S2
  εm : Fin M → Freq → Bdry → ℝ
  εm_mem : ∀ m ν b, εm m ν b ∈ Icc (0 : ℝ) 1
  kc : E3 → Matrix (Fin 3) (Fin 3) ℝ
  kmin : ℝ
  kmin_pos : 0 < kmin
  kc_symm : ∀ x, (kc x).IsSymm
  kc_pos : ∀ x v, kmin * ‖v‖ ^ 2 ≤ matQuad (kc x) v
  IsH1bcSolid : H1Field Bdry → Prop
  IsH10Solid : H1Field Bdry → Prop
  H1bc_sub : ∀ θ₁ θ₂, IsH1bcSolid θ₁ → IsH1bcSolid θ₂ → IsH10Solid (H1Field.sub θ₁ θ₂)
  /-- Cavity primal functional `J_P^{cav}[θ̃, ũ⁺]` (Theorem 2b proof Step 2). -/
  JPcav (θ : H1Field Bdry) (uPlusTr : Fin M → Freq → Bdry → S2 → ℝ) : ℝ :=
    (∫ x in Ωsolid, matQuad (kc x) (θ.grad x)) +
    ∑ m : Fin M, ∫ ν, (w ν * ∫ b in voidDiff m, (
      2 * Real.pi * (εm m ν b / (2 - εm m ν b)) *
        (lambertAvg (normal m b) (uPlusTr m ν b) - θ.tr b) ^ 2 +
      2 * ∫ Ω in hemiPlus (normal m b),
        inner ℝ (Ω : E3) (normal m b : E3) *
          (lambertFluct (normal m b) (uPlusTr m ν b) Ω) ^ 2 ∂sphereSurf) ∂μB) ∂μF

/-- Nonlinear `T⁴` 3D coupled radiative–conductive system at arbitrary `T_H > T_C > 0`
(Theorem 5a, 5b, 5c). -/
structure NonlinearCoupledSystem (Freq Bdry : Type*) [MeasurableSpace Freq] [MeasurableSpace Bdry] where
  Ω : Set E3
  measurableSet_Ω : MeasurableSet Ω
  TH : ℝ
  TC : ℝ
  TC_pos : 0 < TC
  TC_lt_TH : TC < TH
  μF : Measure Freq
  μB : Measure Bdry
  ΓH : Set Bdry
  ΓC : Set Bdry
  Γ0spec : Set Bdry
  Γ0diff : Set Bdry
  Γ0per : Set Bdry
  normal : Bdry → S2
  Tw : Bdry → ℝ
  Tw_H : ∀ b ∈ ΓH, Tw b = TH
  Tw_C : ∀ b ∈ ΓC, Tw b = TC
  εw : Freq → Bdry → ℝ
  εw_mem : ∀ ν b, εw ν b ∈ Icc (0 : ℝ) 1
  nIdx : Freq → ℝ
  nIdx_pos : ∀ ν, 0 < nIdx ν
  /-- Planck blackbody radiance `B_ν(T)`, strictly increasing and `C¹` on `[T_C, T_H]`. -/
  B : Freq → ℝ → ℝ
  B_pos : ∀ ν T, 0 < T → 0 < B ν T
  B_strictMono : ∀ ν, StrictMonoOn (B ν) (Ici 0)
  /-- Spectral brightness temperature `T_ν(s) = B_ν⁻¹(s / n_ν²)`. -/
  Tbright : Freq → ℝ → ℝ
  Tbright_left_inv : ∀ ν T, T ∈ Icc TC TH → Tbright ν (nIdx ν ^ 2 * B ν T) = T
  Tbright_right_inv : ∀ ν s, s ∈ Icc (nIdx ν ^ 2 * B ν TC) (nIdx ν ^ 2 * B ν TH) →
    nIdx ν ^ 2 * B ν (Tbright ν s) = s
  Tbright_strictMono : ∀ ν,
    StrictMonoOn (Tbright ν) (Icc (nIdx ν ^ 2 * B ν TC) (nIdx ν ^ 2 * B ν TH))
  Tbright_cont : ∀ ν,
    ContinuousOn (Tbright ν) (Icc (nIdx ν ^ 2 * B ν TC) (nIdx ν ^ 2 * B ν TH))
  /-- Optical coefficients `κ_ν, σ_{s,ν} ≥ 0` and symmetric phase function `Φ_ν ≥ 0`. -/
  κ : Freq → E3 → ℝ
  σs : Freq → E3 → ℝ
  κ_nonneg : ∀ ν x, 0 ≤ κ ν x
  σs_nonneg : ∀ ν x, 0 ≤ σs ν x
  Φ : Freq → E3 → ℝ → ℝ
  Φ_nonneg : ∀ ν x t, 0 ≤ Φ ν x t
  /-- Temperature-dependent symmetric positive-definite conductivity tensor `k_c(x, T)`. -/
  kc : E3 → ℝ → Matrix (Fin 3) (Fin 3) ℝ
  kc_pos : ∀ x T v, 0 < T → 0 ≤ matQuad (kc x T) v

end RadiativeConductiveFiveLaws
