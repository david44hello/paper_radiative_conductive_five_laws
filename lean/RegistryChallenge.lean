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

/-! ### Statements from MasterLemma.lean -/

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
  sorry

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
  sorry

/-! ### Statements from Thm1Bridge.lean -/

/-- **Theorem 1(a) (`thm:bridge`, eq. `eq:thm1a`): Universal 3D sandwich.**
For any `CoupledLinearSystem` with weak solution `(θ, u)`, cross-term integrability `hprimal_int`,
and bounded-below `G_cond` and `G_{rad,eq}`:
1. Universal 3D super-additivity `G_cond + G_{rad,eq} ≤ G_coupled` (holds including transparent
   voids `β_{tr} = 0`), with equality implying simultaneous attainment of `G_cond` and `G_{rad,eq}`.
2. Under positive transport extinction `β_{tr,ν} > 0` on `Ω`, nonemptiness of the Rosseland trial
   set, and the LTE dipole/Tonelli integrability hypotheses `hlte_int`, `G_coupled ≤ G^{3D}_{Rosseland}`. -/
theorem thm1a_universal_3d_sandwich {Freq Bdry : Type*} [MeasurableSpace Freq] [MeasurableSpace Bdry]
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
        ∫ Ω : S2, η.val x * (θ.val x - (uP ν).val x Ω) ∂sphereSurf) S.μF)
    (hcond_bdd : BddBelow {val : ℝ | ∃ θt : H1Field Bdry, S.IsH1bc θt ∧ val = S.Econd θt})
    (hrad_bdd : BddBelow {val : ℝ | ∃ (θt : H1Field Bdry) (ut : Freq → WField Bdry)
      (vt : Freq → E3 → S2 → ℝ), S.PrimalAdmissible θt ut vt ∧ val = S.EradCoup θt ut vt}) :
    S.Gcond + S.GradEq ≤ S.Gcoupled θ u ∧
    ((∀ ν, ∀ x ∈ S.Ω, 0 < S.βtr ν x) →
      ({val : ℝ | ∃ θt : H1Field Bdry, S.IsH1bc θt ∧
        Integrable (fun x => matQuad (S.kc x) (θt.grad x) + S.kR x * ‖θt.grad x‖ ^ 2)
          (volume.restrict S.Ω) ∧
        val = ∫ x in S.Ω, (matQuad (S.kc x) (θt.grad x) + S.kR x * ‖θt.grad x‖ ^ 2)}).Nonempty →
      (∀ θt : H1Field Bdry, S.IsH1bc θt →
        Integrable (fun x => matQuad (S.kc x) (θt.grad x) + S.kR x * ‖θt.grad x‖ ^ 2)
          (volume.restrict S.Ω) →
        (∀ ν, Integrable (fun x => (4 * Real.pi / (3 * S.βtr ν x)) * ‖θt.grad x‖ ^ 2) (volume.restrict S.Ω)) ∧
        (∀ ν x, Integrable (fun Ω : S2 => ((1 / S.βtr ν x) *
          S.CsqrtM ν x (fun ω => inner ℝ (ω : E3) (θt.grad x)) Ω) ^ 2) sphereSurf) ∧
        (∀ ν x Ω, Integrable (fun Ω' : S2 => S.Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * θt.val x) sphereSurf) ∧
        Integrable (fun ν => S.w ν * ∫ x in S.Ω, (4 * Real.pi / (3 * S.βtr ν x)) * ‖θt.grad x‖ ^ 2) S.μF ∧
        (∫ ν, (S.w ν * ∫ x in S.Ω, (4 * Real.pi / (3 * S.βtr ν x)) * ‖θt.grad x‖ ^ 2) ∂S.μF) =
        ∫ x in S.Ω, S.kR x * ‖θt.grad x‖ ^ 2) →
      S.Gcoupled θ u ≤ S.GRosseland) ∧
    (S.Gcoupled θ u = S.Gcond + S.GradEq →
      S.Econd θ = S.Gcond ∧
      S.EradCoup θ (fun ν => (u ν).evenPart)
        (fun ν x Ω => -S.CsqrtM ν x ((u ν).oddPart.val x) Ω) = S.GradEq) := by
  sorry

/-- **Theorem 1(b) (`thm:bridge`, eq. `eq:slab_enclosure`): All-regime two-sided slab enclosure.**
For a homogeneous gray slab of thickness `L > 0` with `k_c > 0`, `κ ≥ 0`, `σ_s ≥ 0`,
`β_{tr} > 0`, `β_2 > 0`, `n > 0`, `σ > 0`, `T_0 > 0`, `ε_w ∈ [0, 1]`, and `τ_S = β_S L ≥ 0`:
1. The actual 1D primal `P_1` bulk integral `∫_0^L (K (s')² + k_* (d')² + α_0 d²) dx + h_w (d(0)² + d(L)²)`
   for the hyperbolic trial `d(x) = d_0 sinh(γ_BL (L/2 - x)) / sinh(γ_BL L/2)` evaluates in
   closed form and minimizes over `d_0 ∈ ℝ` to `K(γ_{BL}, h_w) / L ≤ (k_c + k_R) / L`.
2. For `κ > 0`, the actual 1D dual `P_1` bulk dissipation integral
   `∫_0^L ((1 - q_r)² / k_c + q_r² / k_R + (q_r')² / (k_* γ_dual²)) dx + (2/h_w^{dual}) q_r(0)²`
   for `q_r(x) = r_bulk (1 - c_b cosh(γ_dual (x - L/2)) / cosh(γ_dual L/2))` evaluates in
   closed form and minimizes over `c_b ∈ ℝ` to `L / K(γ_{dual}, h_w^{dual})`.
3. Consequently, any effective conductivity `k_eff` bounded above by the 1D primal `P_1`
   variational integral and below by the 1D dual `P_1` and streaming-kernel integrals satisfies
   `eq:slab_enclosure`. -/
theorem thm1b_slab_enclosure
    {L kc κ σs βtr β2 n σ T0 εw τS keff : ℝ}
    (hL : 0 < L) (hkc : 0 < kc) (hκ : 0 ≤ κ) (_hσs : 0 ≤ σs)
    (hβtr : 0 < βtr) (hβ2 : 0 < β2) (hn : 0 < n) (hσ : 0 < σ) (hT0 : 0 < T0)
    (hεw : εw ∈ Icc (0 : ℝ) 1) (hτS : 0 ≤ τS)
    (hprimal_p1 : ∀ (d0 : ℝ) (s' d d' : ℝ → ℝ),
      let kR := kR_gray n σ T0 βtr
      let K := kc + kR
      let kstar := kc * kR / K
      let α0 := 3 * κ * βtr * kR
      let hw := hwPrimal n σ T0 εw
      (∀ x, s' x = -(1 + 2 * kR / K * d0) / L) →
      (∀ x, HasDerivAt d (d' x) x) →
      Continuous d' → d 0 = d0 → d L = -d0 →
      keff ≤ L * ((∫ x in (0 : ℝ)..L, K * (s' x) ^ 2 + kstar * (d' x) ^ 2 + α0 * (d x) ^ 2) +
        hw * ((d 0) ^ 2 + (d L) ^ 2)))
    (hdual_p1 : 0 < κ → ∀ (qr qr' : ℝ → ℝ),
      let kR := kR_gray n σ T0 βtr
      let K := kc + kR
      let kstar := kc * kR / K
      let γd := gammaDual kc kR κ βtr β2
      let hwd := hwDual n σ T0 εw
      (∀ x, HasDerivAt qr (qr' x) x) → Continuous qr' →
      (εw = 0 → qr 0 = 0 ∧ qr L = 0) →
      let Dval := (∫ x in (0 : ℝ)..L, (1 - qr x) ^ 2 / kc + (qr x) ^ 2 / kR +
        (qr' x) ^ 2 / (kstar * γd ^ 2)) +
        (if εw = 0 then 0 else ((qr 0) ^ 2 + (qr L) ^ 2) / hwd)
      0 < Dval ∧ L / Dval ≤ keff)
    (hdual_stream : ∀ qc qr : ℝ,
      let Dval := L * qc ^ 2 / kc +
        (if εw = 0 then (if qr = 0 then 0 else 1)
         else (2 / εw - 1 + τS) * qr ^ 2 / (4 * n ^ 2 * σ * T0 ^ 3))
      (εw = 0 → qr = 0) → 0 < Dval → L * (qc + qr) ^ 2 / Dval ≤ keff) :
    let kR := kR_gray n σ T0 βtr
    let γBL := gammaBL kc kR κ βtr
    let γD := gammaDual kc kR κ βtr β2
    let hw := hwPrimal n σ T0 εw
    let hwd := hwDual n σ T0 εw
    max (if 0 < κ then Kfunc kc kR L γD hwd else 0)
        (streamingLower kc n σ T0 L εw τS) ≤ keff ∧
    keff ≤ Kfunc kc kR L γBL hw ∧
    Kfunc kc kR L γBL hw ≤ kc + kR := by
  sorry

/-- **Theorem 1(b) mirror collapse and noncommuting limits (`thm:bridge`, eqs. `eq:mirror_collapse`,
`eq:noncommuting_limits`).**
At mirror walls `ε_w = 0` with fixed `L, T_0, n, σ, β > 0` and `g_1, g_2 < 1`:
1. At `κ = 0`, the enclosure collapses identically to `k_eff = k_c`.
2. For `κ > 0`, `eq:mirror_collapse` holds.
3. For any family `k_eff(k_c, κ)` satisfying the mirror enclosure `eq:mirror_collapse`,
   the iterated limits do not commute:
   - `∀ k_c > 0`, `Tendsto (fun κ => k_eff k_c κ / k_c) (𝓝[>] 0) (𝓝 1)` (hence iterated limit `= 1`);
   - `∀ κ ∈ (0, β]`, `Tendsto (fun k_c => k_eff k_c κ / k_c) (𝓝[>] 0) atTop` (`+∞`). -/
theorem thm1b_mirror_and_noncommuting_limits
    {L n σ T0 β g1 g2 : ℝ}
    (hL : 0 < L) (hn : 0 < n) (hσ : 0 < σ) (hT0 : 0 < T0) (hβ : 0 < β)
    (hg1 : g1 < 1) (hg2 : g2 < 1)
    (keff : ℝ → ℝ → ℝ)
    (hbounds : ∀ kc κ : ℝ, 0 < kc → 0 ≤ κ → κ ≤ β →
      let βtr := κ + (1 - g1) * (β - κ)
      let β2 := κ + (1 - g2) * (β - κ)
      let kR := kR_gray n σ T0 βtr
      let γBL := gammaBL kc kR κ βtr
      let γD := gammaDual kc kR κ βtr β2
      max (if 0 < κ then Kfunc kc kR L γD 0 else 0) kc ≤ keff kc κ ∧
      keff kc κ ≤ Kfunc kc kR L γBL 0) :
    (∀ kc : ℝ, 0 < kc → keff kc 0 = kc) ∧
    (∀ kc κ : ℝ, 0 < kc → 0 < κ → κ ≤ β →
      let βtr := κ + (1 - g1) * (β - κ)
      let β2 := κ + (1 - g2) * (β - κ)
      let kR := kR_gray n σ T0 βtr
      let γBL := gammaBL kc kR κ βtr
      let γD := gammaDual kc kR κ βtr β2
      (kc + kR) / (1 + (kR / kc) * tanhDiv (γD * L / 2)) ≤ keff kc κ ∧
      keff kc κ ≤ (kc + kR) / (1 + (kR / kc) * tanhDiv (γBL * L / 2))) ∧
    (∀ kc : ℝ, 0 < kc →
      Tendsto (fun κ => keff kc κ / kc) (𝓝[>] 0) (𝓝 1)) ∧
    (∀ κ : ℝ, 0 < κ → κ ≤ β →
      Tendsto (fun kc => keff kc κ / kc) (𝓝[>] 0) atTop) := by
  sorry

/-! ### Statements from Thm2aComposite.lean -/

/-- **Theorem 2(a) (`thm:composite`, eqs. `eq:hom_loewner`, `eq:HS_upper`):**
1. For a `Y`-periodic 3D composite `P` with symmetric effective tensors `K_hom(k_c)`,
   `K_hom(k_R I)`, `K_hom(k_c + k_R I)`, `K_cell`, `K_{rad,eq}`, and Wiener mean `K_W`,
   the Loewner inequalities
   `K_hom(k_c) + K_{rad,eq} ⪯ K_cell ⪯ K_hom(k_c + k_R I) ⪯ K_W`
   and `K_hom(k_c) + K_hom(k_R I) ⪯ K_hom(k_c + k_R I)` hold.
2. Equality `e · (K_hom(k_c) + K_hom(k_R I)) e = e · K_hom(k_c + k_R I) e` forces any
   minimizing corrector of `K_hom(k_c + k_R I)` to simultaneously attain `K_hom(k_c)` and
   `K_hom(k_R I)`.
3. For macroscopically isotropic two-phase composites with total phase conductivities
   `k_1, k_2 > 0` and volume fraction `φ ∈ [0, 1]`, given the classical Hashin–Shtrikman (1962)
   pure-elliptic upper bound `k_hom(k_c + k_R) ≤ k_{HS}^+(k_1, k_2, φ)`, the coupled isotropic
   conductivity satisfies `k_cell ≤ k_{HS}^+(k_1, k_2, φ) ≤ (1 - φ) k_1 + φ k_2`, with
   `k_{HS}^+(k, k, φ) = k`. -/
theorem thm2a_periodic_composite_and_hs {Freq : Type*} [MeasurableSpace Freq]
    (P : PeriodicCellSystem Freq)
    (KhomCond KhomRad KhomRoss Kcell KradEq Kwiener : Matrix (Fin 3) (Fin 3) ℝ)
    (hSymCond : KhomCond.IsSymm) (hSymRad : KhomRad.IsSymm) (hSymRoss : KhomRoss.IsSymm)
    (hSymCell : Kcell.IsSymm) (hSymRadEq : KradEq.IsSymm) (hSymW : Kwiener.IsSymm)
    (hQuadCond : ∀ e, matQuad KhomCond e = P.KhomCondQuad e)
    (hQuadRad : ∀ e, matQuad KhomRad e = P.KhomRadQuad e)
    (hQuadRoss : ∀ e, matQuad KhomRoss e = P.KhomRossQuad e)
    (hQuadCell : ∀ e, matQuad Kcell e = P.KcellQuad e)
    (hQuadRadEq : ∀ e, matQuad KradEq e = P.KradEqQuad e)
    (hQuadW : ∀ e, matQuad Kwiener e = P.KwienerQuad e)
    (hNonempty : ∀ e, ∃ wVal wGrad t, P.IsH1per wVal wGrad ∧ P.IsRadAdm e wVal wGrad t) :
    (Kcell - (KhomCond + KradEq)).PosSemidef ∧
    (KhomRoss - Kcell).PosSemidef ∧
    (Kwiener - KhomRoss).PosSemidef ∧
    (KhomRoss - (KhomCond + KhomRad)).PosSemidef ∧
    (∀ (e : E3) (wRossVal : E3 → ℝ) (wRossGrad : E3 → E3),
      P.IsH1per wRossVal wRossGrad →
      (∫ y in P.Y, (matQuad (P.kc y) (e + wRossGrad y) + P.kR y * ‖e + wRossGrad y‖ ^ 2)) =
        P.KhomRossQuad e →
      P.KhomCondQuad e + P.KhomRadQuad e = P.KhomRossQuad e →
      (∫ y in P.Y, matQuad (P.kc y) (e + wRossGrad y)) = P.KhomCondQuad e ∧
      (∫ y in P.Y, P.kR y * ‖e + wRossGrad y‖ ^ 2) = P.KhomRadQuad e) ∧
    (∀ k1 k2 φ kcell khomRoss : ℝ, 0 < k1 → 0 < k2 → φ ∈ Icc (0 : ℝ) 1 →
      kcell ≤ khomRoss → khomRoss ≤ kHSUpper k1 k2 φ →
      kcell ≤ kHSUpper k1 k2 φ ∧
      kHSUpper k1 k2 φ ≤ (1 - φ) * k1 + φ * k2 ∧
      kHSUpper k1 k1 φ = k1) := by
  sorry

/-! ### Statements from Thm2bVoids.lean -/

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
  sorry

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
  sorry

/-! ### Statements from Thm2cSpectral.lean -/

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
  sorry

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
  sorry

/-! ### Statements from Thm3Scattering.lean -/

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
  sorry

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
  sorry

/-! ### Statements from Thm4MLI.lean -/

/-- **Theorem 4(a) (`thm:mli`, eq. `eq:mli_schur`): Linearized MLI Anderson–Duffin identity.**
For an `N`-shield network with symmetric nonnegative conductive and radiative conductances
`g_c, g_r` whose grounded interior Laplacian blocks `L_c, L_r` are positive definite:
1. `L_c + L_r` and the Anderson–Duffin parallel sum `L_c : L_r = L_c (L_c + L_r)⁻¹ L_r` are
   positive definite, and `L_c : L_r = (L_c⁻¹ + L_r⁻¹)⁻¹`.
2. Letting `θ_c^*` and `θ_r^*` be the decoupled minimizers achieving `G_spacer` and `G_{MLI,vac}`,
   and `θ^*` the coupled minimizer achieving `G_{MLI,coupled}`,
   `G_{MLI,coupled} = G_spacer + G_{MLI,vac} + (θ_c^* - θ_r^*)ᵀ (L_c : L_r) (θ_c^* - θ_r^*) ≥ G_spacer + G_{MLI,vac}`,
   with equality iff `θ_c^* = θ_r^*`. -/
theorem thm4a_mli_anderson_duffin {N : ℕ}
    (gc gr : Fin (N + 2) → Fin (N + 2) → ℝ)
    (hgc_symm : ∀ i j, gc i j = gc j i) (hgr_symm : ∀ i j, gr i j = gr j i)
    (hgc_nonneg : ∀ i j, 0 ≤ gc i j) (hgr_nonneg : ∀ i j, 0 ≤ gr i j)
    (hLc : (groundedLaplacian gc).PosDef) (hLr : (groundedLaplacian gr).PosDef)
    (θc θr θstar : Fin N → ℝ)
    (hθc : ∀ v : Fin N → ℝ, mliEnergy gc (extendTemps 1 0 θc) ≤ mliEnergy gc (extendTemps 1 0 v))
    (hθr : ∀ v : Fin N → ℝ, mliEnergy gr (extendTemps 1 0 θr) ≤ mliEnergy gr (extendTemps 1 0 v))
    (hθstar : ∀ v : Fin N → ℝ,
      mliEnergy gc (extendTemps 1 0 θstar) + mliEnergy gr (extendTemps 1 0 θstar) ≤
      mliEnergy gc (extendTemps 1 0 v) + mliEnergy gr (extendTemps 1 0 v)) :
    let Lc := groundedLaplacian gc
    let Lr := groundedLaplacian gr
    let Psum := parallelSum Lc Lr
    let Gspacer := mliEnergy gc (extendTemps 1 0 θc)
    let Gvac := mliEnergy gr (extendTemps 1 0 θr)
    let Gcoup := mliEnergy gc (extendTemps 1 0 θstar) + mliEnergy gr (extendTemps 1 0 θstar)
    Psum.PosDef ∧
    Psum = (Lc⁻¹ + Lr⁻¹)⁻¹ ∧
    Gcoup = Gspacer + Gvac + vecQuad Psum (fun i => θc i - θr i) ∧
    Gspacer + Gvac ≤ Gcoup ∧
    (Gcoup = Gspacer + Gvac ↔ θc = θr) := by
  sorry

/-- **Theorem 4(b) (`thm:mli`, eqs. `eq:mli_nl`, `eq:poly_fact`):
Nonlinear `T⁴` discrete MLI bound and proportional-chain telescoping dichotomy.**
1. Exact 4th-order factorization `eq:poly_fact` and power inequality
   `(a - b)(a⁴ - b⁴) ≥ (16/25)(a^{5/2} - b^{5/2})²` for all `a, b ≥ 0`.
2. For any nonlinear `T⁴` MLI network solution `T` with `g_c, g_r ≥ 0` symmetric,
   `(L_c + L_r).PosDef`, and `T_H > T_C ≥ 0`:
   - discrete maximum principle `T_C ≤ T_j ≤ T_H` for all `j`;
   - `Q_{MLI,NL} ≥ (16/25) ((T_H^{5/2} - T_C^{5/2})² / (T_H⁴ - T_C⁴)) G_spacer + Q_{MLI,vac}^{NL} ≥ (16/25) Q_spacer + Q_{MLI,vac}^{NL}`.
3. For any nearest-neighbor chain with strictly positive radiative conductances `g_{r,j,j+1} > 0`
   and proportional conductive edges `g_{c,j,j+1} = c · g_{r,j,j+1}` (`c ≥ 0`), the coupled heat
   flow telescopes identically to `Q_{MLI,NL} = Q_spacer + Q_{MLI,vac}^{NL}` (zero excess). -/
theorem thm4b_mli_nonlinear_and_telescoping {N : ℕ}
    (gc gr : Fin (N + 2) → Fin (N + 2) → ℝ)
    (hgc_symm : ∀ i j, gc i j = gc j i) (hgr_symm : ∀ i j, gr i j = gr j i)
    (hgc_nonneg : ∀ i j, 0 ≤ gc i j) (hgr_nonneg : ∀ i j, 0 ≤ gr i j)
    (hLsum : (groundedLaplacian gc + groundedLaplacian gr).PosDef)
    {TH TC Q : ℝ} (hTC : 0 ≤ TC) (hTC_lt : TC < TH)
    (T : Fin (N + 2) → ℝ) (hsol : IsNonlinearMLISolution gc gr TH TC Q T) :
    -- (1) Exact 4th-order factorization and (a-b)(a⁴-b⁴) ≥ (16/25)(a^{5/2}-b^{5/2})²
    (∀ x : ℝ, 25 * (1 - x ^ 2) * (1 - x ^ 8) - 16 * (1 - x ^ 5) ^ 2 =
      (x - 1) ^ 4 * (3 * x ^ 2 + 4 * x + 3) * (3 * x ^ 4 + 8 * x ^ 3 + 8 * x ^ 2 + 8 * x + 3)) ∧
    (∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      (16 / 25 : ℝ) * (a ^ ((5 : ℝ) / 2) - b ^ ((5 : ℝ) / 2)) ^ 2 ≤ (a - b) * (a ^ 4 - b ^ 4)) ∧
    -- (2) Discrete maximum principle T_C ≤ T_j ≤ T_H
    (∀ j : Fin (N + 2), TC ≤ T j ∧ T j ≤ TH) ∧
    -- (3) Nonlinear 16/25 MLI bound eq:mli_nl and its (16/25) Q_spacer + Q_vac corollary
    (let Gspacer := mliCond gc
     let Qspacer := Gspacer * (TH - TC)
     let QvacNL := mliCond gr * (TH ^ 4 - TC ^ 4)
     (16 / 25 : ℝ) * ((TH ^ ((5 : ℝ) / 2) - TC ^ ((5 : ℝ) / 2)) ^ 2 / (TH ^ 4 - TC ^ 4)) * Gspacer +
       QvacNL ≤ Q ∧
     (16 / 25 : ℝ) * Qspacer + QvacNL ≤ Q) ∧
    -- (4) Proportional nearest-neighbor chain zero-excess telescoping dichotomy
    (∀ c : ℝ, 0 ≤ c →
      (∀ i j : Fin (N + 2), (i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val) → gc i j = 0 ∧ gr i j = 0) →
      (∀ j : Fin (N + 1), 0 < gr ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
        ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩) →
      (∀ i j : Fin (N + 2), gc i j = c * gr i j) →
      Q = mliCond gc * (TH - TC) + mliCond gr * (TH ^ 4 - TC ^ 4)) := by
  sorry

/-- **Theorem 4(c) (`thm:mli`, eq. `eq:mli_jensen`):
Spectral-selectivity Jensen bound and discrete-vs-continuous shield crossover.**
1. For `N` ideal parallel non-gray vacuum shields with positive spectral gap resistances
   `r_{j,ν} ≥ 1` and Planck-weighted averages `r̄_j = W_tot⁻¹ ∫ π w_ν r_{j,ν} dν`,
   the series conductance satisfies `G_{MLI,vac} ≥ W_tot A / ∑_j r̄_j`.
2. Comparing `N` equal gray diffuse vacuum shields of emissivity `ε_s ∈ (0, 1]` between walls
   of emissivity `ε_w ∈ (0, 1]` against a continuous gray medium of optical depths `τ_tr, τ_S`:
   - (i) if `N (2/ε_s - 1) > τ_S`, then `G_{MLI,vac} < G_coupled` whenever `G_coupled` obeys
     the streaming-kernel lower bound;
   - (ii) if `(3/4) τ_tr > N (2/ε_s - 1)`, then `G_{rad,scat} < G_{MLI,vac}` whenever
     `G_{rad,scat}` obeys the isotropic `κ = 0` primal upper bound. -/
theorem thm4c_mli_jensen_and_crossover
    {Freq : Type*} [MeasurableSpace Freq] (μF : Measure Freq)
    (N : ℕ) {A Wtot : ℝ} (hA : 0 < A) (hWtot : 0 < Wtot)
    (w : Freq → ℝ) (hw_pos : ∀ ν, 0 < w ν)
    (hw_int : Integrable (fun ν => Real.pi * w ν) μF)
    (hWtot_eq : ∫ ν, Real.pi * w ν ∂μF = Wtot)
    (r : Fin (N + 1) → Freq → ℝ)
    (hr_ge : ∀ j ν, 1 ≤ r j ν)
    (hr_int : ∀ j, Integrable (fun ν => Real.pi * w ν * r j ν) μF)
    (hr_inv_int : ∀ j, Integrable (fun ν => Real.pi * w ν / r j ν) μF) :
    let Gr : Fin (N + 1) → ℝ := fun j => A * ∫ ν, Real.pi * w ν / r j ν ∂μF
    let rBar : Fin (N + 1) → ℝ := fun j => (1 / Wtot) * ∫ ν, Real.pi * w ν * r j ν ∂μF
    let GmliVac : ℝ := (∑ j : Fin (N + 1), (Gr j)⁻¹)⁻¹
    Wtot * A / (∑ j : Fin (N + 1), rBar j) ≤ GmliVac ∧
    (∀ (εs εw τS τtr Gcoupled GradScat : ℝ),
      εs ∈ Ioc (0 : ℝ) 1 → εw ∈ Ioc (0 : ℝ) 1 → 0 ≤ τS → 0 ≤ τtr →
      let Gshields := Wtot * A / (2 / εw - 1 + (N : ℝ) * (2 / εs - 1))
      ((N : ℝ) * (2 / εs - 1) > τS →
        Wtot * A / (2 / εw - 1 + τS) ≤ Gcoupled → Gshields < Gcoupled) ∧
      ((3 / 4 : ℝ) * τtr > (N : ℝ) * (2 / εs - 1) →
        GradScat ≤ Wtot * A / (2 / εw - 1 + (3 / 4) * τtr) → GradScat < Gshields)) := by
  sorry

/-! ### Statements from Thm5Nonlinear.lean -/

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
  sorry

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
  sorry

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
  sorry

end RadiativeConductiveFiveLaws
