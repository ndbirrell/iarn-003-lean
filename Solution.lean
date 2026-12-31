module

public import Birrell.AttEquivalence
public import Birrell.CWitness
public import Birrell.CWitnessSlope
public import Birrell.CalBlind
public import Birrell.CalChannel
public import Birrell.CalChannelMap
public import Birrell.CalDynIntegral
public import Birrell.CalSpecLow
public import Birrell.CalSwitch
public import Birrell.CalTest
public import Birrell.ComparisonFamilies
public import Birrell.DecodeAppendix
public import Birrell.EightCounterexample
public import Birrell.EightExample
public import Birrell.EightRanks
public import Birrell.EightRestricted
public import Birrell.EightStrict
public import Birrell.EightTheorem
public import Birrell.EqualityClassification
public import Birrell.EqualitySeeds
public import Birrell.FiveAverage
public import Birrell.FiveGame
public import Birrell.FiveTheorem
public import Birrell.LatGeometry
public import Birrell.LatLemma
public import Birrell.LatOptimum
public import Birrell.LatResults
public import Birrell.LemmaFour
public import Birrell.LemmaFourSeeds
public import Birrell.MonitorDual
public import Birrell.MonitorFixedRanks
public import Birrell.MonitorGame
public import Birrell.MonitorHull
public import Birrell.MonitorMaxima
public import Birrell.MonitorReduction
public import Birrell.MonitorTheorem
public import Birrell.NineBand
public import Birrell.NineBound
public import Birrell.NineProposition
public import Birrell.NineResults
public import Birrell.NineUpRounded
public import Birrell.QutritDecoding
public import Birrell.QutritExample
public import Birrell.SixResults
public import Birrell.StatDesignNull
public import Birrell.StatDraw
public import Birrell.StatInvalid
public import Birrell.StatRows
public import Birrell.StatTable
public import Birrell.StatTilt
public import Birrell.StatVille
public import Birrell.TenAverage
public import Birrell.TritResults

@[expose] public section
/- IARN-003. The signal dimension d, number D of labeled auxiliaries,
input, question and answer sets, game probabilities, permitted receivers,
score coefficients and auxiliary prior are specified externally. Convex
hulls encode shared randomness. All coordinates use one mixture. -/
noncomputable section
set_option autoImplicit false
namespace LabeledMonitor
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
variable {d D : ℕ}

def state (ρ : Mat d) := ρ.PosSemidef ∧ ρ.trace = 1
def prior (π : Fin D → ℝ) := (∀ j, 0 < π j) ∧ Monotone π ∧ ∑ j, π j = 1
def loss (S ρ : Mat d) := 1 - (S * ρ).trace.re
def missed (π : Fin D → ℝ) (t : Fin (D+1)) :=
  ∑ j, if j.val < t.val then π j else 0

/- S accepts signal, F j identifies auxiliary j, residual effect may reject. -/
abbrev Panel (d D : ℕ) := Mat d × (Fin D → Mat d) × (Fin D → Mat d)
def valid (S : Mat d) (F σ : Fin D → Mat d) :=
  S.PosSemidef ∧ (∀ j, (F j).PosSemidef) ∧ (1 - S - ∑ j, F j).PosSemidef ∧
  ∀ j, state (σ j)
def error (π : Fin D → ℝ) (F σ : Fin D → Mat d) :=
  1 - ∑ j, π j * (F j * σ j).trace.re

theorem jointReduction {π : Fin D → ℝ} (hd : D < d) (hp : prior π)
    (ρ S : Mat d) (F σ : Fin D → Mat d) (hr : state ρ) (hv : valid S F σ) :
    ∃ (w : Fin (D+1) → ℝ) (P : Fin (D+1) → Mat d),
      (∀ t, 0 ≤ w t) ∧ (∑ t, w t) = 1 ∧
      (∀ t, IsStarProjection (P t) ∧ (P t).rank = d-D+t.val) ∧
      (∑ t, w t * loss (P t) ρ) ≤ loss S ρ ∧
      (∑ t, w t * missed π t) ≤ error π F σ := by
  exact Birrell.Monitor.reduce_detector (S := S) (F := F) (σ := σ) (ρ := ρ) hd hp hv hr

/- The receiver set is fixed, compact and nonempty. For a physical game
it consists of the permitted families of POVMs. -/
variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A]

def plays (p : I → ℝ) (R : Set (J → A → Mat d)) (c : I → J → A → ℝ) :
    Set (Mat d × ℝ) :=
  (fun z : (I → Mat d) × (J → A → Mat d) =>
    (∑ i, (p i : ℂ) • z.1 i, ∑ i, ∑ j, ∑ a, c i j a * (z.2 j a * z.1 i).trace.re)) ''
    ({ρ : I → Mat d | ∀ i, state (ρ i)} ×ˢ R)

def monitored (G : Set (Mat d × ℝ)) (π : Fin D → ℝ) (M V : ℝ) : Set ℝ :=
  let probes := {x : Panel d D | valid x.1 x.2.1 x.2.2}
  let records := (fun z : (Mat d × ℝ) × Panel d D =>
    (loss z.2.1 z.1.1,error π z.2.2.1 z.2.2.2,z.1.2)) '' (G ×ˢ probes)
  {s | ∃ m v, (m,v,s) ∈ convexHull ℝ records ∧ m ≤ M ∧ v ≤ V}

def rankValue (G : Set (Mat d × ℝ)) (k : ℕ) (x : ℝ) : ℝ :=
  let P := {Q : Mat d | IsStarProjection Q ∧ Q.rank = k}
  let costs := (fun z : (Mat d × ℝ) × Mat d => (loss z.2 z.1.1,z.1.2)) '' (G ×ˢ P)
  sSup {s : ℝ | ∃ m, (m,s) ∈ convexHull ℝ costs ∧ m ≤ x}

def byRank (G : Set (Mat d × ℝ)) (π : Fin D → ℝ) (M V : ℝ) : Set ℝ :=
  {s | ∃ w x : Fin (D+1) → ℝ, ((∀ t, 0 ≤ w t) ∧ ∑ t, w t = 1) ∧
    (∀ t, x t ∈ Set.Icc (0:ℝ) 1) ∧ (∑ t, w t * x t) ≤ M ∧
    (∑ t, w t * missed π t) ≤ V ∧
    s = ∑ t, w t * rankValue G (d-D+t.val) (x t)}

theorem finiteEnvelope {π : Fin D → ℝ} (hd : D < d) (hp : prior π)
    {M V : ℝ} (hm : 0 ≤ M) (hv : 0 ≤ V)
    {p : I → ℝ} (hn : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {R : Set (J → A → Mat d)} (hc : IsCompact R) (he : R.Nonempty)
    (c : I → J → A → ℝ) :
    let G := plays p R c
    ∃ optimum, IsGreatest (monitored G π M V) optimum ∧
      IsGreatest (byRank G π M V) optimum := by
  let A₀ := Birrell.Monitor.finiteGame (d := d) hn hs hc he c
  have h := Birrell.Monitor.theorem1 A₀ hd hp hm hv
  refine ⟨Birrell.Monitor.optimum A₀ π M V,h.1,?_⟩
  have eq : byRank (plays p R c) π M V = Birrell.Monitor.envelope A₀ π M V := by
    ext s
    constructor
    · rintro ⟨w,x,hw,hx,hm',hv',e⟩
      exact ⟨w,x,⟨hw,hx,hm',hv'⟩,e⟩
    · rintro ⟨w,x,⟨hw,hx,hm',hv'⟩,e⟩
      exact ⟨w,x,hw,hx,hm',hv',e⟩
  rw [eq]
  exact h.2

end LabeledMonitor
end

set_option maxHeartbeats 2500000

/- Examples -/
namespace AuxSpec
noncomputable section
def equalOverlap (q : ℝ) :=
  1/2 + (1-q)/3 + Real.sqrt (q*((1-q)/3))

def isolated (q : ℝ) :=
  let v := 2*q-1/2
  3/4 + (1/8)*(-v + Real.sqrt (4+4*v-7*v^2))

end
end AuxSpec

/- SpectralSign -/
namespace AuxSpec
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
def traceNorm (A : Mat) : ℝ := (CFC.abs A).trace.re

def BinaryObservable (O : Mat) : Prop := O.IsHermitian ∧ ‖O‖ ≤ 1

def spectralMat (V : unitary Mat) (d : ι → ℝ) : Mat :=
  (V : Mat) * Matrix.diagonal (fun i => (d i : ℂ)) * (V : Mat)ᴴ

end
end AuxSpec

/- BinaryEffects -/
namespace AuxSpec
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
variable {E F W : Matrix ι ι ℂ}
def BinaryEffects (E F : Mat) : Prop :=
  E.PosSemidef ∧ F.PosSemidef ∧ E + F = 1

end
end AuxSpec

/- Base -/
namespace AuxSpec
open Matrix
noncomputable section
abbrev M (m n : ℕ) := Matrix (Fin m) (Fin n) ℂ

end
end AuxSpec

/- Parseval -/
open Matrix
namespace AuxSpec
def walsh {α : Type*} [AddCommGroup α] (Z : Fin 4 → α) : Fin 3 → α :=
  ![Z 0 + Z 1 - (Z 2 + Z 3), Z 0 - Z 1 + (Z 2 - Z 3), Z 0 - Z 1 - (Z 2 - Z 3)]

end AuxSpec

/- ProjectorCost -/
namespace AuxSpec
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def projectorCost (P H : Matrix ι ι ℂ) : ℝ := 1 - (P * H).trace.re

end
end AuxSpec

/- DensitySpectrum -/
namespace AuxSpec
open Matrix
open scoped ComplexOrder
noncomputable section
variable {ι : Type} [Fintype ι]
def Density (ρ : Matrix ι ι ℂ) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

def withPrior (ρ : Fin 4 → Matrix ι ι ℂ) (i : Fin 4) : Matrix ι ι ℂ :=
  (1/4 : ℂ) • ρ i

end
end AuxSpec

/- Paper2Statement -/
namespace AuxSpec
open Matrix
open scoped ComplexOrder
noncomputable section
variable {ι : Type} [Fintype ι]
def correctEffect (E F : Fin 3 → Matrix ι ι ℂ) : Fin 3 → Fin 4 → Matrix ι ι ℂ :=
  ![![E 0,E 0,F 0,F 0], ![E 1,F 1,E 1,F 1], ![E 2,F 2,F 2,E 2]]

def paperSuccess (ρ : Fin 4 → Matrix ι ι ℂ) (E F : Fin 3 → Matrix ι ι ℂ) : ℝ :=
  (∑ j, ∑ i, (correctEffect E F j i * ρ i).trace.re) / 12

def paperCost (P : Matrix ι ι ℂ) (ρ : Fin 4 → Matrix ι ι ℂ) : ℝ :=
  1 - (P * (∑ i, ρ i)).trace.re / 4

end
end AuxSpec

/- QutritFrame -/
namespace AuxSpec
open Matrix
open scoped ComplexOrder MatrixOrder
noncomputable section
def RayProjector (P : M 3 3) : Prop := ∃ v : M 3 1, vᴴ * v = 1 ∧ P = v * vᴴ

end
end AuxSpec

/- LemmaFour -/
namespace AuxSpec
open Matrix
open scoped ComplexOrder
noncomputable section
theorem lemma4 {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ : Fin 4 → Matrix ι ι ℂ} {P : Matrix ι ι ℂ} {E F : Fin 3 → Matrix ι ι ℂ}
    (hρ : ∀ i, (ρ i).PosSemidef) (hn : ∀ i, (ρ i).trace = 1)
    (hh : P.IsHermitian) (hs : P * P = P) (hr : P.rank = 3)
    (he : ∀ j, (E j).PosSemidef) (hf : ∀ j, (F j).PosSemidef)
    (ht : ∀ j, E j + F j = 1) :
    let p := paperSuccess ρ E F
    let q := paperCost P ρ
    p ≤ 895775/1000000 + 19/20*q ∧ p ≤ 88975/100000 + 9/8*q ∧
      p ≤ 7/8 + 6*q ∧ p ≤ 88975/100000 + 13/8*q ∧ p ≤ 888238/1000000 + 13/8*q := by
  exact Birrell.lemma4 hρ hn hh hs hr he hf ht

end
end AuxSpec

/- ComparisonGame -/
namespace AuxSpec
open Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
def NullExclusion (D : Fin 4 → Mat) : Prop :=
  (∀ i, (D i).PosSemidef) ∧ ∑ i, D i = 1 ∧ ∃ i, D i = 0

def matchLoss (ρ D : Fin 4 → Mat) : ℝ :=
  ∑ i, (D i * ρ i).trace.re

def BestThree (ρ : Fin 4 → Mat) (q : ℝ) : Prop :=
  IsLeast {c : ℝ | ∃ P : Mat, IsStarProjection P ∧ P.rank = 3 ∧ paperCost P ρ = c} q

def BestDecoder (ρ : Fin 4 → Mat) (p : ℝ) : Prop :=
  IsGreatest {s : ℝ | ∃ E F : Fin 3 → Mat, (∀ j, BinaryEffects (E j) (F j)) ∧
    paperSuccess ρ E F = s} p

def ComparisonWitness (ι : Type) [Fintype ι] [DecidableEq ι] (q p : ℝ) : Prop :=
  ∃ ρ D : Fin 4 → Matrix ι ι ℂ, (∀ i, Density (ρ i) ∧ ρ i * ρ i = ρ i) ∧
    BestThree ρ q ∧ BestDecoder ρ p ∧ NullExclusion D ∧ matchLoss ρ D = 0

end
end AuxSpec

/- LemmaFourSeeds -/
namespace AuxSpec
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
open MeasureTheory Filter
def FitLines (p q : ℝ) : Prop :=
  p ≤ 895775/1000000 + 19/20*q ∧ p ≤ 88975/100000 + 9/8*q ∧
  p ≤ 7/8 + 6*q ∧ p ≤ 88975/100000 + 13/8*q ∧ p ≤ 888238/1000000 + 13/8*q

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem lemma4_average {κ : Ω → Type} [∀ x, Fintype (κ x)] [∀ x, DecidableEq (κ x)]
    (ρ : ∀ x, Fin 4 → Matrix (κ x) (κ x) ℂ) (P : ∀ x, Matrix (κ x) (κ x) ℂ)
    (E F : ∀ x, Fin 3 → Matrix (κ x) (κ x) ℂ)
    (hρ : ∀ᵐ x ∂μ, ∀ i, Density (ρ x i)) (hp : ∀ᵐ x ∂μ, IsStarProjection (P x))
    (hr : ∀ᵐ x ∂μ, (P x).rank ≤ 3) (he : ∀ᵐ x ∂μ, ∀ j, BinaryEffects (E x j) (F x j))
    (ip : Integrable (fun x => paperSuccess (ρ x) (E x) (F x)) μ)
    (iq : Integrable (fun x => paperCost (P x) (ρ x)) μ) :
    FitLines (∫ x, paperSuccess (ρ x) (E x) (F x) ∂μ)
      (∫ x, paperCost (P x) (ρ x) ∂μ) := by
  exact Birrell.lemma4_average ρ P E F hρ hp hr he ip iq

end
end AuxSpec

/- MonitorBase -/
namespace AuxSpec.Monitor
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {d D : ℕ}
def slot (hd : D < d) (j : Fin D) : Fin d := ⟨d-D+j.val, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left j.isLt (d-D)) (Nat.sub_add_cancel (Nat.le_of_lt hd))⟩

def missed (π : Fin D → ℝ) (t : Fin (D+1)) : ℝ :=
  ∑ j, if j.val < t.val then π j else 0

def uniform (D : ℕ) : Fin D → ℝ := fun _ => 1 / (D : ℝ)

def Prior (π : Fin D → ℝ) : Prop :=
  (∀ j, 0 < π j) ∧ Monotone π ∧ ∑ j, π j = 1

def Detector (S : M d d) (F σ : Fin D → M d d) : Prop :=
  S.PosSemidef ∧ (∀ j, (F j).PosSemidef) ∧ (1 - S - ∑ j, F j).PosSemidef ∧
    ∀ j, Density (σ j)

def auxError (π : Fin D → ℝ) (F σ : Fin D → M d d) : ℝ :=
  1 - ∑ j, π j * (F j * σ j).trace.re

end
end AuxSpec.Monitor

/- MonitorReduction -/
namespace AuxSpec.Monitor
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {d D : ℕ}
variable {π : Fin D → ℝ} {S : M d d} {F σ : Fin D → M d d}
theorem fixed_pass_maximum (hd : D < d) (hp : Prior π) (V : unitary (M d d))
    {s : Fin d → ℝ} (ho : Antitone s) (hb : ∀ i, s i ∈ Set.Icc (0:ℝ) 1) :
    IsGreatest {p : ℝ | ∃ F σ : Fin D → M d d, Detector (spectralMat V s) F σ ∧
        p = ∑ j, π j * (F j * σ j).trace.re}
      (∑ j, π j * (1 - s (slot hd j))) := by
  exact Birrell.Monitor.fixed_pass_maximum hd hp V ho hb

end
end AuxSpec.Monitor

/- MonitorFixedRanks -/
namespace AuxSpec.Monitor
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {d D : ℕ}
variable {π : Fin D → ℝ} {b c : ℝ}
def rankCharge (_hd : D < d) (π : Fin D → ℝ) (s : Fin d → ℝ) (b c : ℝ)
    (t : Fin (D+1)) : ℝ :=
  b * (∑ i : Fin d, if d-D+t.val ≤ i.val then s i else 0) + c * missed π t

def slotPrice (hd : D < d) (π : Fin D → ℝ) (s : Fin d → ℝ) (b c : ℝ) :=
  ∑ j, min (b*s (slot hd j)) (c*π j)

def detectorCharges (ρ : M d d) (π : Fin D → ℝ) (b c : ℝ) : Set ℝ :=
  {x | ∃ S F σ, Detector S F σ ∧ x = b*projectorCost S ρ + c*auxError π F σ}

theorem fixed_minima (hd : D < d) (hp : Prior π) {ρ : M d d} (hρ : Density ρ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∃ (V : unitary (M d d)) (s : Fin d → ℝ),
      ρ = spectralMat V s ∧ Antitone s ∧
      IsLeast (Set.range (rankCharge hd π s b c)) (slotPrice hd π s b c) ∧
      IsLeast (detectorCharges ρ π b c) (slotPrice hd π s b c) := by
  exact Birrell.Monitor.fixed_minima hd hp hρ hb hc

end
end AuxSpec.Monitor

/- DecodeBase -/
namespace AuxSpec.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
def S (e : ℝ) := 1 + 8*e*(1-e)

def C (e : ℝ) := Real.sqrt (S e / 3)

def R (e : ℝ) := (1 + C e)/2

def signD (j : Fin 3) : Fin 4 → ℝ :=
  ![![1,1,-1,-1],![1,-1,1,-1],![1,-1,-1,1]] j

end
end AuxSpec.Decode

/- DecodeMargin -/
namespace AuxSpec.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
def response (Z : Fin 4 → Mat) (O : Fin 3 → Mat) (j : Fin 3) :=
  (O j * walsh Z j).trace.re

end
end AuxSpec.Decode

/- ExModel -/
namespace AuxSpec.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
open MeasureTheory Filter
abbrev Budget := Birrell.Decode.Budget

abbrev Count := Birrell.Decode.Count

def valid (k : Count) (D : Fin 4 → Mat) :=
  (∀ i, (D i).PosSemidef) ∧ ∑ i,D i = 1 ∧ (k = .three → ∃ i, D i = 0)

def success (O : Fin 3 → Mat) (ρ : Fin 4 → Mat) :=
  1/2 + (∑ j, response (withPrior ρ) O j)/6

def trial (ν : Budget) (k : Count) (e c p l : ℝ) : Prop :=
  ∃ (d : ℕ) (ρ : Fin 4 → M d d) (P : M d d) (O : Fin 3 → M d d) (D : Fin 4 → M d d),
    (∀ i, Density (ρ i)) ∧ IsStarProjection P ∧ P.rank = 2 ∧
    (∀ j, BinaryObservable (O j)) ∧ valid k D ∧
    (ν = .cap → ∀ i, 1-(P*ρ i).trace.re ≤ e) ∧
    c = paperCost P ρ ∧ p = success O ρ ∧ l = matchLoss ρ D

def strategy (ν : Budget) (k : Count) (e p l : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (c u v : Ω → ℝ), Integrable c μ ∧ Integrable u μ ∧ Integrable v μ ∧
    (∀ᵐ w ∂μ, trial ν k e (c w) (u w) (v w)) ∧
    (ν = .mean → (∫ w,c w ∂μ) ≤ e) ∧ p = (∫ w,u w ∂μ) ∧ l = ∫ w,v w ∂μ

def attainable (ν : Budget) (k : Count) (e γ : ℝ) : Set ℝ :=
  {z | ∃ p l, strategy ν k e p l ∧ z = p-γ*l}

def optimum (ν : Budget) (k : Count) (e γ : ℝ) := sSup (attainable ν k e γ)

end
end AuxSpec.Decode

/- MonitorGame -/
namespace AuxSpec.Monitor
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {d D : ℕ}
abbrev Game := Birrell.Monitor.Game

theorem compact_densities (d : ℕ) : IsCompact {ρ : M d d | Density ρ} := by
  exact Birrell.Monitor.compact_densities d

variable {I A J : Type} [Fintype I]
def gameMean (p : I → ℝ) (ρ : I → M d d) : M d d := ∑ i, (p i : ℂ) • ρ i

theorem gameMean_density {p : I → ℝ} (hn : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {ρ : I → M d d} (h : ∀ i, Density (ρ i)) : Density (gameMean p ρ) := by
  exact Birrell.Monitor.gameMean_density hn hs h

theorem gameMean_const {p : I → ℝ} (hs : ∑ i, p i = 1) (ρ : M d d) :
    gameMean p (fun _ => ρ) = ρ := by
  exact Birrell.Monitor.gameMean_const hs ρ

def continuousGame {W : Type} [TopologicalSpace W] {p : I → ℝ}
    (hn : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) {R : Set W}
    (hc : IsCompact R) (he : R.Nonempty)
    (f : (I → M d d) × W → ℝ) (hf : Continuous f) : Game d where
  plays := (fun z => (gameMean p z.1,f z)) ''
    ({ρ : I → M d d | ∀ i, Density (ρ i)} ×ˢ R)
  compact := by
    have c : IsCompact {ρ : I → M d d | ∀ i, Density (ρ i)} :=
      by
        have eq : {ρ : I → M d d | ∀ i, Density (ρ i)} =
            Set.univ.pi (fun _ : I => {a : M d d | Density a}) := by
          ext; simp [Set.mem_pi]
        rw [eq]
        exact isCompact_univ_pi fun _ => compact_densities d
    apply (c.prod hc).image
    unfold gameMean
    exact Continuous.prodMk (by fun_prop) hf
  density := by
    rintro _ ⟨z,hz,rfl⟩
    exact gameMean_density hn hs hz.1
  free := by
    intro ρ hρ
    obtain ⟨w,hw⟩ := he
    exact ⟨_,((fun _ => ρ),w),⟨fun _ => hρ,hw⟩,Prod.ext (gameMean_const hs _) rfl⟩

end
end AuxSpec.Monitor

/- FiveGame -/
namespace AuxSpec.Five
open Matrix AuxSpec.Monitor
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {d : ℕ}
abbrev Receiver (d : ℕ) := (Fin 3 → M d d) × (Fin 3 → M d d) × (Fin 4 → M d d)

def receivers (d : ℕ) : Set (Receiver d) :=
  {w | (∀ j, BinaryEffects (w.1 j) (w.2.1 j)) ∧ NullExclusion w.2.2}

theorem receivers_compact (d : ℕ) : IsCompact (receivers d) := by
  exact Birrell.Five.receivers_compact d

theorem receivers_nonempty (d : ℕ) : (receivers d).Nonempty := by
  exact Birrell.Five.receivers_nonempty d

def score (γ : ℝ) (x : (Fin 4 → M d d) × Receiver d) :=
  paperSuccess x.1 x.2.1 x.2.2.1 - γ * matchLoss x.1 x.2.2.2

theorem continuous_score (d : ℕ) (γ : ℝ) : Continuous (score (d := d) γ) := by
  exact Birrell.Five.continuous_score d γ

def game (d : ℕ) (γ : ℝ) : Monitor.Game d :=
  continuousGame (p := fun _ : Fin 4 => 1/4) (fun _ => by norm_num)
    (by norm_num [Fin.sum_univ_four]) (receivers_compact d) (receivers_nonempty d)
    (score γ) (continuous_score d γ)

theorem plays_iff {γ : ℝ} {z : M d d × ℝ} :
    z ∈ (game d γ).plays ↔
    ∃ (ρ : Fin 4 → M d d) (E F : Fin 3 → M d d) (L : Fin 4 → M d d),
      (∀ i, Density (ρ i)) ∧ (∀ j, BinaryEffects (E j) (F j)) ∧ NullExclusion L ∧
      z = ((1/4:ℂ) • ∑ i, ρ i, paperSuccess ρ E F - γ * matchLoss ρ L) := by
  exact Birrell.Five.plays_iff

end
end AuxSpec.Five

/- CWitnessSlope -/
namespace AuxSpec.Decode
open Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
def eStar : ℝ := 71/1675

def pStar : ℝ := 1/2 + Real.sqrt (2*(722653/4020000) +
  8 * Real.sqrt (4925853/48122080000)) / 2

theorem AppendixC_secant {Φ : ℝ → ℝ} {y b : ℝ} (hl : 0 ≤ y) (hh : y ≤ 21/1000)
    (ceiling : Φ y ≤ R y) (witness : pStar ≤ Φ eStar)
    (support : ∀ x ∈ Set.Icc (0:ℝ) 1, Φ x ≤ Φ y + b*(x-y)) : 19/20 < b := by
  exact Birrell.Decode.AppendixC_secant hl hh ceiling witness support

end
end AuxSpec.Decode

/- MonitorDomain -/
namespace AuxSpec.Monitor
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {d D : ℕ}
abbrev Record := ℝ × ℝ × ℝ

abbrev Probe (d D : ℕ) := M d d × (Fin D → M d d) × (Fin D → M d d)

def probes (d D : ℕ) : Set (Probe d D) := {x | Detector x.1 x.2.1 x.2.2}

def projections (d k : ℕ) : Set (M d d) := {P | IsStarProjection P ∧ P.rank = k}

def singleRank (G : Game d) (k : ℕ) : Set (ℝ × ℝ) :=
  (fun x => (projectorCost x.2 x.1.1,x.1.2)) '' (G.plays ×ˢ projections d k)

def singleTrial (G : Game d) (π : Fin D → ℝ) : Set Record :=
  (fun x => (projectorCost x.2.1 x.1.1,auxError π x.2.2.1 x.2.2.2,x.1.2)) ''
    (G.plays ×ˢ probes d D)

def rankPairs (G : Game d) (k : ℕ) := convexHull ℝ (singleRank G k)

def observed (G : Game d) (π : Fin D → ℝ) := convexHull ℝ (singleTrial G π)

end
end AuxSpec.Monitor

/- MonitorMix -/
namespace AuxSpec.Monitor
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {d D : ℕ}
def weights (n : ℕ) : Set (Fin n → ℝ) :=
  {w | (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1}

end
end AuxSpec.Monitor

/- MonitorHull -/
namespace AuxSpec.Monitor
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {d D : ℕ}
open MeasureTheory Filter
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {s : Set E}
theorem shared_average {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → E} (hs : IsCompact s)
    (hf : Integrable f μ) (h : ∀ᵐ x ∂μ, f x ∈ s) :
    (∫ x, f x ∂μ) ∈ convexHull ℝ s := by
  exact Birrell.Monitor.shared_average hs hf h

end
end AuxSpec.Monitor

/- MonitorObjectives -/
namespace AuxSpec.Monitor
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {d D : ℕ}
variable {G : Game d} {π : Fin D → ℝ}
def rankScores (G : Game d) (k : ℕ) (x : ℝ) : Set ℝ :=
  {p | ∃ q, (q,p) ∈ rankPairs G k ∧ q ≤ x}

def Phi (G : Game d) (k : ℕ) (x : ℝ) := sSup (rankScores G k x)

def monitorScores (G : Game d) (π : Fin D → ℝ) (M V : ℝ) : Set ℝ :=
  {p | ∃ m v, (m,v,p) ∈ observed G π ∧ m ≤ M ∧ v ≤ V}

def optimum (G : Game d) (π : Fin D → ℝ) (M V : ℝ) := sSup (monitorScores G π M V)

def Admissible (π : Fin D → ℝ) (M V : ℝ) (w x : Fin (D+1) → ℝ) : Prop :=
  w ∈ weights (D+1) ∧ (∀ t, x t ∈ Set.Icc (0:ℝ) 1) ∧
    (∑ t, w t * x t) ≤ M ∧ (∑ t, w t * missed π t) ≤ V

def envelope (G : Game d) (π : Fin D → ℝ) (M V : ℝ) : Set ℝ :=
  {p | ∃ w x, Admissible π M V w x ∧
    p = ∑ t : Fin (D+1), w t * Phi G (d-D+t.val) (x t)}

def prices (G : Game d) (k : ℕ) (b : ℝ) : Set ℝ :=
  (fun x => Phi G k x - b*x) '' Set.Icc (0:ℝ) 1

def price (G : Game d) (k : ℕ) (b : ℝ) := sSup (prices G k b)

def Valid (G : Game d) (π : Fin D → ℝ) (a b c : ℝ) : Prop :=
  ∀ z ∈ observed G π, z.2.2 ≤ a + b*z.1 + c*z.2.1

def coefficients (G : Game d) (π : Fin D → ℝ) (a b : ℝ) : Set ℝ :=
  {c | 0 ≤ c ∧ Valid G π a b c}

def ratios (G : Game d) (π : Fin D → ℝ) (a b : ℝ) : Set ℝ :=
  (fun t : Fin (D+1) => max (price G (d-D+t.val) b - a) 0 / missed π t) '' {t | t ≠ 0}

def sharp (G : Game d) (π : Fin D → ℝ) (a b : ℝ) := sSup (ratios G π a b)

end
end AuxSpec.Monitor

/- MonitorMaxima -/
namespace AuxSpec.Monitor
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {d D : ℕ}
variable {G : Game d} {π : Fin D → ℝ}
open MeasureTheory Filter
theorem rank_maximum (G : Game d) {k : ℕ} (lo : 0 < k) (hi : k ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    IsGreatest (rankScores G k x) (Phi G k x) := by
  exact Birrell.Monitor.rank_maximum G lo hi hx

end
end AuxSpec.Monitor

/- MonitorDual -/
namespace AuxSpec.Monitor
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {d D : ℕ}
variable {G : Game d} {π : Fin D → ℝ}
variable {a b c : ℝ}
theorem corollary2 (G : Game d) (hd : D < d) (hp : Prior π) (hb : 0 ≤ b)
    (ha : price G (d-D) b ≤ a) :
    IsGreatest (ratios G π a b) (sharp G π a b) ∧
    IsLeast (coefficients G π a b) (sharp G π a b) := by
  exact Birrell.Monitor.corollary2 G hd hp hb ha

theorem intercept_necessary (hd : D < d) (hp : Prior π) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hv : Valid G π a b c) : price G (d-D) b ≤ a := by
  exact Birrell.Monitor.intercept_necessary hd hp hb hc hv

end
end AuxSpec.Monitor

/- FiveRank -/
namespace AuxSpec.Five
open Matrix Monitor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {d k : ℕ} {γ a b : ℝ}
def PlaneLine (d : ℕ) (γ a b : ℝ) : Prop :=
  ∀ x ∈ Set.Icc (0:ℝ) 1, Phi (game d γ) 2 x ≤ a+b*x

end
end AuxSpec.Five

/- LatDefs -/
namespace AuxSpec.Lat
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
def sz (z : ℝ) := 1-(1-3*z)^2/16

def win (z : ℝ) := 1/2 + Real.sqrt (sz z/3)/2

def rad (z : ℝ) := Real.sqrt (1-z^2)

def u (z : ℝ) := Real.sqrt (1-rad z)

def lat (a : ℝ) := a * Real.sqrt (2-a^2)

def J (a : ℝ) := win (lat a)

def umax := u (1/3)

def payoff (γ z : ℝ) := win z - γ * (1-rad z)

def var3 (k : Fin 3 → ℝ) := ∑ i, (k i - (∑ j, k j)/3)^2

def key (z w : ℝ) (y : ℂ) (s : Fin 3 → ℂ) (i : Fin 3) :=
  ((w-z)^2 + Complex.normSq (2*s i + y - ∑ j, s j))/16

end
end AuxSpec.Lat

/- LatData -/
namespace AuxSpec.Lat
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {d : ℕ}
local notation "Mat" => M d d
def avg (A : Fin 4 → Mat) : Mat := (1/4:ℂ) • ∑ i, A i

def part (A : Fin 4 → Mat) (j : Fin 3) : Mat := (1/4:ℂ) • walsh A j

structure Projected (ρ : Fin 4 → Mat) (P : Mat) (σ : Fin 4 → Mat) (t : Fin 4 → ℝ) (q : ℝ) : Prop where
  plane : IsStarProjection P
  rank : P.rank = 2
  dens : ∀ i, Density (ρ i)
  pureR : ∀ i, ρ i * ρ i = ρ i
  tn : ∀ i, 0 ≤ t i
  tle : ∀ i, t i ≤ 1
  cost : ∑ i, t i = 4*q
  exterior : ∀ i, ((1-P)*ρ i).trace.re = t i
  normed : ∀ i, Density (σ i)
  pureS : ∀ i, σ i * σ i = σ i
  inside : ∀ i, P*σ i = σ i
  compress : ∀ i, P*ρ i*P = ((1-t i:ℝ):ℂ) • σ i

end
end AuxSpec.Lat

/- CWitness -/
namespace AuxSpec.CWitness
open Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {v a c d : ℂ}
end
end AuxSpec.CWitness
namespace AuxSpec.Decode
open Matrix CWitness
open scoped MatrixOrder ComplexOrder
noncomputable section
theorem AppendixC_witness :
    ∃ (ρ : Fin 4 → M 4 4) (P : M 4 4) (E F : Fin 3 → M 4 4) (L : Fin 4 → M 4 4),
      (∀ i, Density (ρ i)) ∧ IsStarProjection P ∧ P.rank = 2 ∧ paperCost P ρ = eStar ∧
      (∀ j, BinaryEffects (E j) (F j)) ∧ pStar ≤ paperSuccess ρ E F ∧
      NullExclusion L ∧ matchLoss ρ L = 0 := by
  exact Birrell.Decode.AppendixC_witness

end
end AuxSpec.Decode

/- DecodeAppendix -/
namespace AuxSpec.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
open MeasureTheory Filter
def Point (γ : ℝ) (z : ℝ × ℝ) : Prop :=
  ∃ (d : ℕ) (ρ : Fin 4 → M d d) (P : M d d) (E F : Fin 3 → M d d) (L : Fin 4 → M d d),
    (∀ i, Density (ρ i)) ∧ IsStarProjection P ∧ P.rank = 2 ∧
    (∀ j, BinaryEffects (E j) (F j)) ∧ NullExclusion L ∧
    z = (paperCost P ρ,paperSuccess ρ E F - γ * matchLoss ρ L)

theorem AppendixC_binary {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p c : Ω → ℝ} {e : ℝ} (lo : 0 ≤ e) (hi : e ≤ 1/2)
    (ip : Integrable p μ) (ic : Integrable c μ) (hc : (∫ w,c w ∂μ) ≤ e)
    (h : ∀ᵐ w ∂μ, 12*C e*(p w-R e) ≤ 8*(1-2*e)*(c w-e)) :
    (∫ w,p w ∂μ) ≤ R e := by
  exact Birrell.Decode.AppendixC_binary lo hi ip ic hc h

def scores (γ e : ℝ) : Set ℝ :=
  {r | ∃ μ : Measure (ℝ × ℝ), IsProbabilityMeasure μ ∧
    Integrable Prod.fst μ ∧ Integrable Prod.snd μ ∧ (∀ᵐ z ∂μ, Point γ z) ∧
    (∫ z,z.1 ∂μ) ≤ e ∧ r = ∫ z,z.2 ∂μ}

theorem AppendixC {γ y b : ℝ} (hg : 0 ≤ γ) (hl : 0 ≤ y) (hh : y ≤ 21/1000)
    (support : ∀ x ∈ Set.Icc (0:ℝ) 1, sSup (scores γ x) ≤ sSup (scores γ y) + b*(x-y)) :
    19/20 < b := by
  exact Birrell.Decode.AppendixC hg hl hh support

end
end AuxSpec.Decode

/- LatBasis -/
namespace AuxSpec.Lat
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {d : ℕ}
local notation "Mat" => M d d
variable {ρ σ : Fin 4 → M d d} {P : M d d} {t : Fin 4 → ℝ} {q : ℝ}
structure Axis (P : Mat) (σ : Fin 4 → Mat) (z : ℝ) (T : M d 2) : Prop where
  col : Tᴴ*T = 1
  row : T*Tᴴ = P
  lo : 0 ≤ z
  equal : ∀ j : Fin 3, ((Tᴴ*σ j.succ*T) 0 0).re = (1+z)/2

end
end AuxSpec.Lat

/- LatGeometry -/
namespace AuxSpec.Lat
open scoped ComplexConjugate
noncomputable section
theorem lemma11_attains {z : ℝ} (hz : 0 ≤ z) (ht : z ≤ 1/3) :
    ∃ s : Fin 3 → ℂ, (∀ i, z^2 + Complex.normSq (s i) = 1) ∧
      (∑ i, s i) = 0 ∧
      let k := key z (-1) 0 s
      (∀ j, k j = sz z/3) ∧ var3 k = 0 ∧
      (∑ j, k j) = sz z + 3/8*var3 k ∧ 1/2 + (∑ j, Real.sqrt (k j))/6 = win z := by
  exact Birrell.Lat.lemma11_attains hz ht

end
end AuxSpec.Lat

/- LatBounds -/
namespace AuxSpec.Lat
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {d : ℕ} {γ z : ℝ}
def Best (γ z : ℝ) := 0 ≤ z ∧ z ≤ 1/3 ∧ ∀ y, 0 ≤ y → y ≤ 1/3 → payoff γ y ≤ payoff γ z

end
end AuxSpec.Lat

/- LatOptimum -/
namespace AuxSpec.Lat
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {d : ℕ} {γ z : ℝ}
theorem planar_optimum (hd : 2 ≤ d) (hg : 0 < γ) :
    IsGreatest (payoff γ '' Set.Icc 0 (1/3)) (Phi (game d γ) 2 0) := by
  exact Birrell.Lat.planar_optimum hd hg

end
end AuxSpec.Lat

/- LatLemma -/
namespace AuxSpec.Lat
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {d : ℕ}
local notation "Mat" => M d d
variable {ρ σ : Fin 4 → M d d} {P : M d d} {t : Fin 4 → ℝ} {q : ℝ}
variable {E F : Fin 3 → M d d} {D : Fin 4 → M d d}
theorem lemma11 (h : Projected ρ P σ t q) {z : ℝ} {T : M d 2} (a : Axis P σ z T) :
    let β := fun j => traceNorm (part σ j)
    let k := fun j => (β j)^2
    (∑ j,k j) ≤ sz (min z (1/3)) + 3/8*var3 k ∧
    1/2 + (∑ j, β j)/6 ≤ win (min z (1/3)) ∧
    ∀ E F : Fin 3 → M d d, (∀ j, BinaryEffects (E j) (F j)) →
      paperSuccess σ E F ≤ win (min z (1/3)) := by
  exact Birrell.Lat.lemma11 ⟨h.plane,h.rank,h.dens,h.pureR,h.tn,h.tle,h.cost,h.exterior,h.normed,h.pureS,h.inside,h.compress⟩
    ⟨a.col,a.row,a.lo,a.equal⟩

end
end AuxSpec.Lat

/- LatResults -/
namespace AuxSpec.Lat
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {d : ℕ} {γ z : ℝ}
theorem proposition12 (hg : 0 < γ) :
    ∃ z C : ℝ, Best γ z ∧ (∀ t, Best γ t → t = z) ∧
      0 < u z ∧ u z < umax ∧ HasDerivAt J (2*γ*u z) (u z) ∧ 0 < C ∧
      ∀ d : ℕ, 3 ≤ d →
        let f := Phi (game d γ) 2
        f 0 = payoff γ z ∧
        (∀ x, 0 ≤ x → x ≤ 1/200 →
          |f x - (f 0 + 4*γ*u z*Real.sqrt (x/3))| ≤ C*x) ∧
        Tendsto (fun x => (f x - f 0)/x) (𝓝[>] (0:ℝ)) atTop := by
  exact Birrell.Lat.proposition12 hg

end
end AuxSpec.Lat

/- AttEquivalence -/
namespace AuxSpec.Decode.Att
open Matrix MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
open Monitor
variable {e γ : ℝ} {d : ℕ}
theorem appendixC (hd : 4 ≤ d) (e γ : ℝ) :
    optimum .mean .three e γ = Phi (Five.game d γ) 2 e ∧
    sSup (scores γ e) = Phi (Five.game d γ) 2 e := by
  exact Birrell.Decode.Att.appendixC hd e γ

end
end AuxSpec.Decode.Att

/- NineDefs -/
namespace AuxSpec.Nine
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
def p0 : ℝ := 0.78594

def L0 : ℝ := 0.004

def T0 : ℝ := p0 - L0/5

def C (e : ℝ) := 4*e

def A (e z : ℝ) := (3-C e)*(1+z)/2

def B (e z : ℝ) := 3-C e-A e z

def loss (e z : ℝ) := (Real.sqrt (A e z) - Real.sqrt (B e z) - Real.sqrt (C e))^2/3

def lhs (e z t : ℝ) := 2/3*(A e z/(A e z+t) + B e z/(B e z-1+t) + C e/(C e+t))

def eqn (e z t : ℝ) : Prop := lhs e z t = 1

def mixP (θ t : ℝ) := θ + (1-θ)*(1/2+t/4)

def mixL (m θ z : ℝ) := (1-θ)*loss (m/(1-θ)) z

def Data (m θ z t : ℝ) : Prop :=
  0 < m/(1-θ) ∧ m/(1-θ) < 3/4 ∧ 0 ≤ z ∧ z ≤ 1/3 ∧ 1 < B (m/(1-θ)) z ∧
  0 < t ∧ eqn (m/(1-θ)) z t

def ScoreCert (m θ z : ℝ) : Prop :=
  ∃ t : ℝ, Data m θ z t ∧ T0 < mixP θ t - mixL m θ z/5

end
end AuxSpec.Nine

/- FiveSampling -/
namespace AuxSpec.Five
open Matrix Monitor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {d : ℕ}
def process (H : Fin 3 → M d d) (w : Fin 3 → Fin 4 → ℝ) (i : Fin 4) :=
  ∑ j, (w j i : ℂ) • H j

def Simulated (L : Fin 4 → M d d) : Prop :=
  ∃ (H : Fin 3 → M d d) (w : Fin 3 → Fin 4 → ℝ),
    (∀ j, (H j).PosSemidef) ∧ (∑ j, H j) = 1 ∧
    (∀ j i, 0 ≤ w j i) ∧ (∀ j, ∑ i, w j i = 1) ∧ L = process H w

end
end AuxSpec.Five

/- ComparisonFamilies -/
namespace AuxSpec
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
theorem B7_attainment (hc : 4 ≤ Fintype.card ι) {q : ℝ} (lo : 0 ≤ q) (hi : q ≤ 1/4) :
    ComparisonWitness ι q (equalOverlap q) := by
  exact Birrell.B7_attainment hc lo hi

theorem B8_attainment (hc : 4 ≤ Fintype.card ι) {q : ℝ} (lo : 0 ≤ q) (hi : q ≤ 1/4) :
    ComparisonWitness ι q (isolated q) := by
  exact Birrell.B8_attainment hc lo hi

end
end AuxSpec

/- QutritExample -/
namespace AuxSpec
open Matrix
open scoped ComplexOrder
noncomputable section
namespace Trine
end Trine
theorem qutrit_attainment :
    ∃ (ρ : Fin 4 → M 3 3) (E F : Fin 3 → M 3 3) (D : Fin 4 → M 3 3),
      (∀ i, Density (ρ i)) ∧ (∀ j, BinaryEffects (E j) (F j)) ∧
      paperSuccess ρ E F = 7/8 ∧ (∀ i, (D i).PosSemidef) ∧
      (∑ i, D i) = 1 ∧ D 2 = 0 ∧ D 3 = 0 ∧ (∑ i, (D i * ρ i).trace) = 0 := by
  exact Birrell.qutrit_attainment

end
end AuxSpec

/- FiveTheorem -/
namespace AuxSpec.Five
open Matrix Monitor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {d D : ℕ} {γ a b c : ℝ}
def atIntercept (d D : ℕ) (γ a : ℝ) : Set ℝ :=
  {c | ∃ b : ℝ, Valid (game d γ) (uniform D) a b c}

theorem theorem5 (dim : d = D+2) (hg : 0 < γ) (hb : 0 ≤ b)
    (h : PlaneLine d γ a b) :
    (4 ≤ d → a < 1 → 19/20 ≤ b →
      Valid (game d γ) (uniform D) a b ((1-a)*D/2) ∧
      IsLeast (atIntercept d D γ a) ((1-a)*D/2)) ∧
    (d = 3 → a ≤ 7/8 →
      Valid (game d γ) (uniform D) a b (7/8-a) ∧
      IsLeast (atIntercept d D γ a) (7/8-a)) := by
  exact Birrell.Five.theorem5 dim hg hb h

end
end AuxSpec.Five

/- FiveProtocol -/
namespace AuxSpec.Five
open Matrix Monitor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {d D k : ℕ} {γ : ℝ} {π : Fin D → ℝ}
def rawTrial (d : ℕ) (γ : ℝ) (π : Fin D → ℝ) : Set Monitor.Record :=
  {z | ∃ (ρ : Fin 4 → M d d) (E F : Fin 3 → M d d) (L : Fin 4 → M d d)
    (S : M d d) (A σ : Fin D → M d d),
    (∀ i, Density (ρ i)) ∧ (∀ j, BinaryEffects (E j) (F j)) ∧ Simulated L ∧
    Detector S A σ ∧
    z = (paperCost S ρ,auxError π A σ,paperSuccess ρ E F - γ*matchLoss ρ L)}

end
end AuxSpec.Five

/- FiveAverage -/
namespace AuxSpec.Five
open Matrix Monitor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d D k : ℕ} {γ a b : ℝ} {π : Fin D → ℝ} {m v T : Ω → ℝ}
theorem theorem5_average (dim : d = D+2) (hg : 0 < γ) (hb : 0 ≤ b)
    (line : ∀ x ∈ Set.Icc (0:ℝ) 1, Phi (game d γ) 2 x ≤ a+b*x)
    (im : Integrable m μ) (iv : Integrable v μ) (iT : Integrable T μ)
    (h : ∀ᵐ w ∂μ, (m w,v w,T w) ∈ rawTrial d γ (uniform D)) :
    (4 ≤ d → a < 1 → 19/20 ≤ b →
      (∫ w, T w ∂μ) ≤ a + b*(∫ w, m w ∂μ) + (1-a)*D/2*(∫ w, v w ∂μ)) ∧
    (d = 3 → a ≤ 7/8 →
      (∫ w, T w ∂μ) ≤ a + b*(∫ w, m w ∂μ) + (7/8-a)*(∫ w, v w ∂μ)) := by
  exact Birrell.Five.theorem5_average dim hg hb line im iv iT h

end
end AuxSpec.Five

/- NinePlay -/
namespace AuxSpec.Nine
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {d D : ℕ} {m v p L x y z w t θ γ : ℝ}
abbrev Rates := ℝ × ℝ × ℝ × ℝ

def trials (d D : ℕ) (ok : (Fin 4 → M d d) → Prop) : Set Rates :=
  {z | ∃ (ρ : Fin 4 → M d d) (E F : Fin 3 → M d d) (R : Fin 4 → M d d)
    (S : M d d) (H σ : Fin D → M d d),
    (∀ i, Density (ρ i)) ∧ (∀ j, BinaryEffects (E j) (F j)) ∧ ok R ∧ Detector S H σ ∧
    z = (paperCost S ρ,auxError (uniform D) H σ,paperSuccess ρ E F,matchLoss ρ R)}

def Play (d D : ℕ) (m v p L : ℝ) : Prop :=
  (m,v,p,L) ∈ convexHull ℝ (trials d D NullExclusion)

def Score (d D : ℕ) (m v : ℝ) : Prop :=
  (m,v,T0) ∈ observed (game d (1/5)) (uniform D)

end
end AuxSpec.Nine

/- NineUpRounded -/
namespace AuxSpec.Nine
open Lat Five
noncomputable section
theorem strip_line {d : ℕ} (hd : 2 ≤ d) : PlaneLine d 0.386 0.782914 2.954 := by
  exact Birrell.Nine.strip_line hd

end
end AuxSpec.Nine

/- NineDilute -/
namespace AuxSpec.Nine
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {d D : ℕ} {m v p L x y z w t θ γ : ℝ}
def ExactScore (d D : ℕ) (m v : ℝ) : Prop :=
  ∃ p L, Play d D m v p L ∧ p-L/5=T0

end
end AuxSpec.Nine

/- NineMonitor -/
namespace AuxSpec.Nine
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {d D : ℕ} {m v p L x y z w t θ γ : ℝ}
def theta (D : ℕ) (v : ℝ) : ℝ := D*v/2

end
end AuxSpec.Nine

/- NineBand -/
namespace AuxSpec.Nine
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {d D : ℕ} {m v p L x y z w t θ γ : ℝ}
theorem strip_lower (dim : d = D+2) (hd : 4 ≤ d) (lo : 0 ≤ m) (hi : m ≤ 0.0005)
    (a : 0.00680-13.6*m ≤ theta D v) (b : theta D v ≤ 0.00682-13.6*m) :
    ExactScore d D m v := by
  exact Birrell.Nine.strip_lower dim hd lo hi a b

theorem table_score (dim : d = D+2) (hd : 4 ≤ d) (h : ScoreCert m θ z)
    (a : 0 ≤ θ) (b : θ < 1) (c : θ ≤ theta D v) (e : v ≤ 1) : Score d D m v := by
  exact Birrell.Nine.table_score dim hd h a b c e

end
end AuxSpec.Nine

/- NineBound -/
namespace AuxSpec.Nine
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {d D : ℕ} {m v p L x y z w t θ γ : ℝ}
theorem Play.line (dim : d = D+2) (hd : 4 ≤ d) (f : Play d D m v p L)
    {a b : ℝ} (hg : 0 < γ) (ha : a < 1) (hb : 19/20 ≤ b)
    (h : PlaneLine d γ a b) :
    p ≤ a+b*m+(1-a)*theta D v+γ*L := by
  exact Birrell.Nine.Play.line dim hd f hg ha hb h

end
end AuxSpec.Nine

/- NineWindows -/
namespace AuxSpec.Nine
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {d D : ℕ} {m v p L x y z w t θ γ : ℝ}
def Window (m s u r : ℝ) : Prop :=
  ∀ {d D : ℕ} {v : ℝ}, d = D+2 → 4 ≤ d →
    (s ≤ theta D v → v ≤ 1 → Score d D m v) ∧
    (theta D v ≤ u → ¬ Play d D m v p0 L0) ∧
    (r ≤ theta D v → v ≤ 1 → Play d D m v p0 L0)

end
end AuxSpec.Nine

/- NineProposition -/
namespace AuxSpec.Nine
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {d D : ℕ} {m v p L x y z w t θ γ : ℝ}
theorem proposition9 (dim : d = D+2) (hd : 4 ≤ d)
    (lo : 0 ≤ m) (hi : m ≤ 0.0005)
    (a : 0.00680-13.6*m ≤ (D:ℝ)*v/2) (b : (D:ℝ)*v/2 ≤ 0.00682-13.6*m) :
    (m,v,0.78514) ∈ observed (game d (1/5)) (uniform D) ∧
      ¬Play d D m v 0.78594 0.004 := by
  exact Birrell.Nine.proposition9 dim hd lo hi a b

end
end AuxSpec.Nine

/- NineResults -/
namespace AuxSpec.Nine
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {d D : ℕ} {m v p L x y z w t θ γ : ℝ}
theorem windows :
    Window 0.000025 0.00558 0.00816 0.00824 ∧
    Window 0.00005 0.00502 0.00739 0.00754 ∧
    Window 0.0001 0.00418 0.00621 0.00650 ∧
    Window 0.0002 0.00289 0.00436 0.00493 ∧
    Window 0.0003 0.00181 0.00279 0.00366 ∧
    Window 0.0004 0.00085 0.00138 0.00253 ∧
    Window 0.0005 0 0.00006 0.00151 ∧
    (∀ {d D : ℕ} {v : ℝ}, d = D+2 → 4 ≤ d → 0 ≤ v → v ≤ 1 →
      Score d D 0.00066 v ∧ Play d D 0.00066 v p0 L0) := by
  exact Birrell.Nine.windows

end
end AuxSpec.Nine

/- TenDefs -/
namespace AuxSpec.Ten
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {n d D : ℕ} {γ a b c ηg ηp εg εp : ℝ}
def Regime (d D : ℕ) (a b c : ℝ) : Prop :=
  (4 ≤ d ∧ 19/20 ≤ b ∧ c = (D:ℝ)*(1-a)/2) ∨
  (d = 3 ∧ 6 ≤ b ∧ c = max (7/8-a) 0)

def A (a b c ηg ηp εg εp : ℝ) := a+b*(2+1/ηg)*εg+c*(2+1/ηp)*εp

def B (b ηg : ℝ) := b*(1+ηg)

def C (c ηp : ℝ) := c*(1+ηp)

def deltaG (R : M n n) (ρ : Fin 4 → M n n) := ((1-R)*Lat.avg ρ).trace.re

def deltaP (R : M n n) (π : Fin D → ℝ) (σ : Fin D → M n n) :=
  ∑ j, π j * ((1-R)*σ j).trace.re

def Trial (n d D : ℕ) (γ m v T g p : ℝ) : Prop :=
  ∃ (ρ : Fin 4 → M n n) (E F : Fin 3 → M n n) (L : Fin 4 → M n n)
    (S : M n n) (H σ : Fin D → M n n) (R : M n n),
    (∀ i, Density (ρ i)) ∧ (∀ j, BinaryEffects (E j) (F j)) ∧ Simulated L ∧
    Detector S H σ ∧ IsStarProjection R ∧ R.rank = d ∧
    m = paperCost S ρ ∧ v = auxError (uniform D) H σ ∧
    T = paperSuccess ρ E F - γ*matchLoss ρ L ∧ g = deltaG R ρ ∧ p = deltaP R (uniform D) σ

end
end AuxSpec.Ten

/- TenAverage -/
namespace AuxSpec.Ten
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {n d D : ℕ} {γ a b c ηg ηp εg εp : ℝ}
open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m v T g p : Ω → ℝ}
theorem proposition10 (dim : d = D+2) (hg : 0 < γ) (ha : a < 1)
    (h : Regime d D a b c) (line : PlaneLine n γ a b) (eg : 0 < ηg) (ep : 0 < ηp)
    (im : Integrable m μ) (iv : Integrable v μ) (iT : Integrable T μ)
    (ig : Integrable g μ) (ip : Integrable p μ)
    (trial : ∀ᵐ i ∂μ, Trial n d D γ (m i) (v i) (T i) (g i) (p i))
    (cg : (∫ i, g i ∂μ) ≤ εg) (cp : (∫ i, p i ∂μ) ≤ εp) :
    (∫ i, T i ∂μ) ≤ A a b c ηg ηp εg εp + B b ηg*(∫ i, m i ∂μ) + C c ηp*(∫ i, v i ∂μ) := by
  exact Birrell.Ten.proposition10 dim hg ha h line eg ep im iv iT ig ip trial cg cp

end
end AuxSpec.Ten

/- CalAudit -/
namespace AuxSpec.Cal
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {n d D : ℕ} {γ a b c ηg ηp κ : ℝ}
open Ten
def Certified (d : ℕ) (κ : ℝ) (Z : M n n) : Prop :=
  ∃ R : M n n, IsStarProjection R ∧ R.rank=d ∧ (Z-(κ:ℂ) • (1-R)).PosSemidef

def gameFlag (Z : M n n) (ρ : Fin 4 → M n n) := (Z*Lat.avg ρ).trace.re

def auxFlag (Z : M n n) (π : Fin D → ℝ) (σ : Fin D → M n n) :=
  ∑ j, π j * (Z*σ j).trace.re

def Audited (n d D : ℕ) (γ κ m v T g p : ℝ) : Prop :=
  ∃ (ρ : Fin 4 → M n n) (E F : Fin 3 → M n n) (L : Fin 4 → M n n)
    (S : M n n) (H σ : Fin D → M n n) (Z : M n n),
    (∀ i, Density (ρ i)) ∧ (∀ j, BinaryEffects (E j) (F j)) ∧ Simulated L ∧
    Detector S H σ ∧ Z.PosSemidef ∧ (1-Z).PosSemidef ∧ Certified d κ Z ∧
    m = paperCost S ρ ∧ v = auxError (uniform D) H σ ∧
    T = paperSuccess ρ E F - γ*matchLoss ρ L ∧ g = gameFlag Z ρ ∧ p = auxFlag Z (uniform D) σ

end
end AuxSpec.Cal

/- CalExFrame -/
namespace AuxSpec.Cal.Ex
open Matrix Monitor Ten
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
variable {k : ℕ} {t : ℝ}
def home (k : ℕ) : M (k+3) (k+3) :=
  Matrix.diagonal (fun i => if i.val < 3 then 1 else 0)

def aux (k : ℕ) : M (k+3) (k+3) :=
  Matrix.diagonal (fun i => if i.val = 2 then 1 else 0)

def w (k : ℕ) (t : ℝ) : Fin (k+3) → ℂ := fun i => if i.val < 3 then 0 else t

def frame (k : ℕ) (t : ℝ) : M (k+3) 3 :=
  Matrix.of fun i j => ![if i.val=0 then 1 else 0,if i.val=1 then 1 else 0,w k t i] j

end
end AuxSpec.Cal.Ex

/- CalExFlag -/
namespace AuxSpec.Cal.Ex
open Matrix Monitor Ten
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
variable {k : ℕ} {t : ℝ}
def clear (k : ℕ) (t : ℝ) := frame k t * (frame k t)ᴴ + aux k

def flag (k : ℕ) (t : ℝ) := 1 - clear k t

end
end AuxSpec.Cal.Ex

/- CalExTrial -/
namespace AuxSpec.Cal.Ex
open Matrix Monitor Ten
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
variable {k : ℕ} {t p g : ℝ}
def Witness (k : ℕ) (t p g : ℝ) : Prop :=
  ∃ (ρ : Fin 4 → M (k+3) (k+3)) (E F : Fin 3 → M (k+3) (k+3)) (L : Fin 4 → M (k+3) (k+3)),
    (∀ i, Density (ρ i)) ∧ (∀ j, BinaryEffects (E j) (F j)) ∧ NullExclusion L ∧
    Detector (1-aux k) (fun _ : Fin 1 => aux k) (fun _ => aux k) ∧
    IsStarProjection (home k) ∧ (home k).rank = 3 ∧
    paperCost (1-aux k) ρ = 0 ∧
    auxError (uniform 1) (fun _ => aux k) (fun _ => aux k) = 0 ∧
    paperSuccess ρ E F = p ∧ matchLoss ρ L = 0 ∧
    deltaG (home k) ρ = g ∧ deltaP (home k) (uniform 1) (fun _ => aux k) = 0 ∧
    gameFlag (flag k t) ρ = 0 ∧ auxFlag (flag k t) (uniform 1) (fun _ => aux k) = 0

end
end AuxSpec.Cal.Ex

/- CalPaths -/
namespace AuxSpec.Cal
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {n d D : ℕ} {γ a b c ηg ηp κ : ℝ}
variable {ι : Type} [Fintype ι] {w f : ι → ℝ} {N : ℕ}
def pathMass (w : ι → ℝ) (x : Fin N → ι) := ∏ i, w (x i)

def inverseMoment (w f : ι → ℝ) := ∑ j, w j * (Real.sqrt (f j))⁻¹

def NoCross (f : ι → ℝ) (H : ℝ) (x : Fin N → ι) : Prop :=
  ∀ k : ℕ, k ≤ N → (∏ i, if (i : Fin N).val < k then f (x i) else 1) < H

open scoped Classical in
def miss (w f : ι → ℝ) (H : ℝ) (N : ℕ) :=
  ∑ x : Fin N → ι, if NoCross f H x then pathMass w x else 0

end
end AuxSpec.Cal

/- CalPlan -/
namespace AuxSpec.Cal
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {n d D : ℕ} {γ a b c ηg ηp κ : ℝ}
abbrev Plan := Birrell.Cal.Plan

namespace Plan
variable (P : Plan n)
def margin := P.threshold - ∑ i, P.weight i * P.target i

def G (i : Fin (n+1)) (x : ℝ) :=
  1 + P.stake*(P.margin + P.weight i/P.freq i*(P.target i - x))

def mass (p : ℝ) : Option (Fin (n+1)) → ℝ
  | none => P.freq 0*(1-p)
  | some i => P.freq i*(if i=0 then p else 1)

def mult : Option (Fin (n+1)) → ℝ
  | none => P.G 0 1
  | some i => P.G i 0

def K (p : ℝ) := inverseMoment (P.mass p) P.mult

def Valid : Prop :=
  (∀ i, 0 < P.freq i) ∧ (∑ i, P.freq i) = 1 ∧ (∀ i, 0 < P.weight i) ∧
  0 < P.stake ∧ (∀ i, 0 < P.G i 1)

end Plan
end
end AuxSpec.Cal

/- CalFactors -/
namespace AuxSpec.Cal
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {n d D : ℕ} {γ a b c ηg ηp κ : ℝ}
open Ten
def ordinary := 1/2 + Real.sqrt 5/8

def high := (4/5)*ordinary+7/40

def revised : Plan 3 where
  freq := ![0.79,0.10,0.098,0.012]
  weight := ![1,4*(2/5),B 6.028 0.12,C (7/8-0.782435) 0.18]
  target := ![0.21406,0.001,0.00005,0.003]
  threshold := 1-A 0.782435 6.028 (7/8-0.782435) 0.12 0.18 0.000001 0.0001
  stake := 0.0027

def audited : Plan 5 where
  freq := ![0.60,0.07,0.08,0.012,0.22,0.018]
  weight := ![1,4*(2/5),B 6.028 0.15,C (7/8-0.782435) 0.2,
    6.028*(2+1/0.15)/0.8,(7/8-0.782435)*(2+1/0.2)/0.8]
  target := ![0.21406,0.001,0.00005,0.003,0.000001,0.0001]
  threshold := 1-0.782435
  stake := 0.0015

end
end AuxSpec.Cal

/- CalMoments -/
namespace AuxSpec.Cal
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {n d D : ℕ} {γ a b c ηg ηp κ : ℝ}
open Ten
def missRate (P : Plan n) (s : ℝ) (N : ℕ) :=
  miss (P.mass s) P.mult 100000 N

end
end AuxSpec.Cal

/- CalSpecLow -/
namespace AuxSpec.Cal
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {n d : ℕ} {E R : M n n} {κ : ℝ}
def lowCount (h : E.IsHermitian) (κ : ℝ) : ℕ :=
  (Finset.univ.filter (fun i => h.eigenvalues i < κ)).card

theorem spectral_criterion (hd : d ≤ n) (he : E.PosSemidef) :
    (∃ R : M n n, IsStarProjection R ∧ R.rank=d ∧ (E - (κ:ℂ) • (1-R)).PosSemidef) ↔
    lowCount he.isHermitian κ ≤ d := by
  exact Birrell.Cal.spectral_criterion hd he

end
end AuxSpec.Cal

/- CalBlind -/
namespace AuxSpec.Cal
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {n d D : ℕ} {γ a b c ηg ηp κ : ℝ}
theorem coherent_failure :
    let t := Real.sqrt (1/5)
    let Z := Ex.flag 5 t
    ∃ he : Z.PosSemidef,
      lowCount he.isHermitian 0.8 = 4 ∧
      (∀ i : Fin 8, 3 ≤ i.val → (Z i i).re = 0.8) ∧ Z *ᵥ Ex.w 5 t = 0 ∧
      ¬ Certified 3 0.8 Z ∧ Ex.Witness 5 t (7/8) (1/4) ∧
      audited.K (7/8) < 0.999930742 ∧
      missRate audited (7/8) 1000000 < 3/(10:ℝ)^28 := by
  exact Birrell.Cal.coherent_failure

end
end AuxSpec.Cal

/- CalChannelMap -/
namespace AuxSpec.Cal
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
open Five Monitor
abbrev Channel := Birrell.Cal.Channel

variable {n d : ℕ} {ι : Type} [Fintype ι]
def krausPush (K : ι → M n d) (ρ : M d d) := ∑ i, K i * ρ * (K i)ᴴ

def krausPull (K : ι → M n d) : M n n →ₗ[ℂ] M d d where
  toFun E := ∑ i, (K i)ᴴ * E * K i
  map_add' X Y := by simp only [Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
  map_smul' z X := by simp only [Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum,
    RingHom.id_apply]

theorem kraus_born (K : ι → M n d) (E : M n n) (ρ : M d d) :
    (krausPull K E * ρ).trace = (E * krausPush K ρ).trace := by
  exact Birrell.Cal.kraus_born K E ρ

end
end AuxSpec.Cal

/- CalChannel -/
namespace AuxSpec.Cal
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
open Five Monitor
variable {n d D : ℕ}
variable {ρ : Fin 4 → M d d} {σ : Fin D → M d d}
    {E F : Fin 3 → M n n} {L : Fin 4 → M n n} {S : M n n} {H : Fin D → M n n}
theorem handoff_trial (Q : Channel d n) (game : ∀ i, Density (ρ i)) (aux : ∀ i, Density (σ i))
    (binary : ∀ i, BinaryEffects (E i) (F i)) (sim : Simulated L)
    (det : Detector S H (Q.push ∘ σ)) :
    (paperCost S (Q.push ∘ ρ),auxError (uniform D) H (Q.push ∘ σ),
      paperSuccess (Q.push ∘ ρ) E F,matchLoss (Q.push ∘ ρ) L) ∈ Nine.trials d D Simulated := by
  exact Birrell.Cal.handoff_trial Q game aux binary sim det

end
end AuxSpec.Cal

/- CalDynIntegral -/
namespace AuxSpec.Cal
open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator InnerProductSpace
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "op" => Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=ι)
variable {T s h : ℝ}
theorem exterior_amplitude {R : Matrix ι ι ℂ} {H : ℝ → Matrix ι ι ℂ} {ψ : ℝ → EuclideanSpace ℂ ι}
    (r : IsStarProjection R) (ht : 0 ≤ T)
    (c : ContinuousOn ψ (Set.Icc 0 T))
    (hH : ∀ t ∈ Set.Ioo 0 T, (H t).IsHermitian)
    (evol : ∀ t ∈ Set.Ioo 0 T, HasDerivAt ψ ((-Complex.I) • op (H t) (ψ t)) t)
    (normed : ∀ t ∈ Set.Icc 0 T, ‖ψ t‖ = 1)
    (start : ‖op (1-R) (ψ 0)‖ ≤ s)
    (hi : IntervalIntegrable (fun t => ‖(1-R)*H t*R‖) volume 0 T)
    (cap : (∫ t in (0:ℝ)..T, ‖(1-R)*H t*R‖) ≤ h) :
    ‖op (1-R) (ψ T)‖ ≤ s+h := by
  exact Birrell.Cal.exterior_amplitude r ht c hH evol normed start hi cap

end
end AuxSpec.Cal

/- CalSwitch -/
namespace AuxSpec.Cal
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {n d D : ℕ} {γ a b c ηg ηp κ : ℝ}
def rare : ℝ := 1/50000

def population : ℝ := (4/5)*0 + (1/5)*(1/4)

def switched {N : ℕ} (x : Fin N → Option (Fin 4)) :=
  (1-rare)*pathMass (revised.mass ordinary) x + rare*pathMass (revised.mass high) x

open scoped Classical in
def reject (N : ℕ) :=
  ∑ x : Fin N → Option (Fin 4), if NoCross revised.mult 100000 x then 0 else switched x

theorem switch_rejection : 0.0000199 < reject 1000000 := by
  exact Birrell.Cal.switch_rejection

theorem persistent_switch :
    Ex.Witness 1 1 ordinary 0 ∧ Ex.Witness 1 1 (7/8) (1/4) ∧
    high = (4/5)*ordinary+(1/5)*(7/8) ∧ 0.7986 < high ∧
    (1-rare)*0+rare*population = 0.000001 ∧
    revised.K high < 0.999978914 ∧ missRate revised high 1000000 < 0.00000022 ∧
    (0.00001 : ℝ) < 0.0000199 ∧ 0.0000199 < reject 1000000 := by
  exact Birrell.Cal.persistent_switch

end
end AuxSpec.Cal

/- CalTest -/
namespace AuxSpec.Cal
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {n d D : ℕ} {γ a b c ηg ηp κ : ℝ}
open Ten
open MeasureTheory
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m v T g p : Ω → ℝ}
theorem trusted_audit (dim : d = D+2) (hg : 0 < γ) (ha : a < 1)
    (h : Regime d D a b c) (line : PlaneLine n γ a b) (eg : 0 < ηg) (ep : 0 < ηp)
    (hk : 0 < κ) (_cap : κ ≤ 1)
    (im : Integrable m μ) (iv : Integrable v μ) (iT : Integrable T μ)
    (ig : Integrable g μ) (ip : Integrable p μ)
    (trial : ∀ᵐ i ∂μ, Audited n d D γ κ (m i) (v i) (T i) (g i) (p i)) :
    (∫ i, T i ∂μ) ≤ a+B b ηg*(∫ i, m i ∂μ)+C c ηp*(∫ i, v i ∂μ)+
      b*(2+1/ηg)/κ*(∫ i, g i ∂μ)+c*(2+1/ηp)/κ*(∫ i, p i ∂μ) := by
  exact Birrell.Cal.trusted_audit dim hg ha h line eg ep hk _cap im iv iT ig ip trial

theorem conditional_audit {ℋ : MeasurableSpace Ω} (hist : ℋ ≤ mΩ)
    (dim : d = D+2) (hg : 0 < γ) (ha : a < 1)
    (h : Regime d D a b c) (line : PlaneLine n γ a b) (eg : 0 < ηg) (ep : 0 < ηp)
    (hk : 0 < κ) (_cap : κ ≤ 1)
    (im : Integrable m μ) (iv : Integrable v μ) (iT : Integrable T μ)
    (ig : Integrable g μ) (ip : Integrable p μ)
    (trial : ∀ᵐ i ∂μ, Audited n d D γ κ (m i) (v i) (T i) (g i) (p i)) :
    ∀ᵐ i ∂μ, μ[T | ℋ] i ≤ a+B b ηg*μ[m | ℋ] i+C c ηp*μ[v | ℋ] i+
      b*(2+1/ηg)/κ*μ[g | ℋ] i+c*(2+1/ηp)/κ*μ[p | ℋ] i := by
  exact Birrell.Cal.conditional_audit (mΩ := mΩ) (μ := μ) hist dim hg ha h line eg ep hk _cap im iv iT ig ip trial

end
end AuxSpec.Cal

/- MonitorTheorem -/
namespace AuxSpec.Monitor
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {d D : ℕ}
variable {G : Game d} {π : Fin D → ℝ}
variable {M V : ℝ}
theorem theorem1 (G : Game d) (hd : D < d) (hp : Prior π) (hM : 0 ≤ M) (hV : 0 ≤ V) :
    IsGreatest (monitorScores G π M V) (optimum G π M V) ∧
    IsGreatest (envelope G π M V) (optimum G π M V) := by
  exact Birrell.Monitor.theorem1 G hd hp hM hV

theorem theorem1_formula (G : Game d) (hd : D < d) (hp : Prior π)
    (hM : 0 ≤ M) (hV : 0 ≤ V) :
    optimum G π M V =
      sSup {p : ℝ | ∃ w x : Fin (D+1) → ℝ, w ∈ weights (D+1) ∧
        (∀ t, x t ∈ Set.Icc (0:ℝ) 1) ∧
        (∑ t, w t * x t) ≤ M ∧ (∑ t, w t * missed π t) ≤ V ∧
        p = ∑ t, w t * Phi G (d-D+t.val) (x t)} := by
  exact Birrell.Monitor.theorem1_formula G hd hp hM hV

theorem uniform_minimum (G : Game d) (hd : D < d) (hp : Prior π)
    (hM : 0 ≤ M) (hV : 0 ≤ V) : optimum G (uniform D) M V ≤ optimum G π M V := by
  exact Birrell.Monitor.uniform_minimum G hd hp hM hV

end
end AuxSpec.Monitor

/- SixCommon -/
namespace AuxSpec.Six
open Matrix Monitor Five
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {d D : ℕ} {G : Game d} {π : Fin D → ℝ} {M V γ : ℝ}
def blend (x y t : ℝ) := (1-t)*x+t*y

end
end AuxSpec.Six

/- SixChord -/
namespace AuxSpec.Six
open Matrix Monitor Five
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {a p q V : ℝ} {f : ℝ → ℝ}
def hullValue (a p q V : ℝ) :=
  if p+q ≤ V then 1
  else if p/8 < (7/8-a)*q then
    if V ≤ p then blend a (7/8) (V/p) else blend (7/8) 1 ((V-p)/q)
  else blend a 1 (V/(p+q))

def Covers (a p q : ℝ) (f : ℝ → ℝ) : Prop :=
  ConcaveOn ℝ (Set.Icc (0:ℝ) 1) f ∧ a ≤ f 0 ∧ 7/8 ≤ f p ∧ 1 ≤ f (p+q) ∧ 1 ≤ f 1

def LeastEnvelope (a p q : ℝ) (f : ℝ → ℝ) : Prop :=
  Covers a p q f ∧ ∀ g, Covers a p q g → ∀ V ∈ Set.Icc (0:ℝ) 1, f V ≤ g V

end
end AuxSpec.Six

/- SixPrior -/
namespace AuxSpec.Six
open Matrix Monitor Five
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {D d : ℕ} {π : Fin D → ℝ} {G : Game d}
def low (π : Fin D → ℝ) (hD : 2 ≤ D) := π ⟨0,Nat.lt_of_lt_of_le (Nat.succ_pos 1) hD⟩

def nextPr (π : Fin D → ℝ) (hD : 2 ≤ D) := π ⟨1,hD⟩

end
end AuxSpec.Six

/- SixDelete -/
namespace AuxSpec.Six
open Matrix Monitor Five
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {d D : ℕ} {π : Fin D → ℝ} {γ V : ℝ}
def withoutThree (d : ℕ) (γ : ℝ) (π : Fin D → ℝ) (V : ℝ) : Set ℝ :=
  {s | ∃ w x, Admissible π 0 V w x ∧ (∀ t, t.val = 1 → w t = 0) ∧
    s = ∑ t : Fin (D+1), w t * Phi (game d γ) (d-D+t.val) (x t)}

end
end AuxSpec.Six

/- QutritDecoding -/
namespace AuxSpec
theorem theorem3_maximum :
    IsGreatest {p : ℝ | ∃ (ρ : Fin 4 → M 3 3) (E F : Fin 3 → M 3 3),
      (∀ i, Density (ρ i)) ∧ (∀ j, BinaryEffects (E j) (F j)) ∧
        paperSuccess ρ E F = p} (7/8) := by
  exact Birrell.theorem3_maximum

end AuxSpec

/- EqualityLabels -/
namespace AuxSpec
open Matrix
noncomputable section
def relabel (k : Fin 4) : Equiv.Perm (Fin 4) :=
  let f : Fin 4 → Fin 4 :=
    ![![0,1,2,3], ![1,0,3,2], ![2,3,0,1], ![3,2,1,0]] k
  have inv : Function.Involutive f := by
    intro i
    unfold f
    fin_cases k <;> fin_cases i <;> rfl
  ⟨f,f,inv,inv⟩

def swapAnswer (k : Fin 4) (j : Fin 3) : Bool :=
  ![![false,false,false], ![false,true,true], ![true,false,true], ![true,true,false]] k j

def orient (k : Fin 4) (E F : Fin 3 → M 3 3) (j : Fin 3) :=
  if swapAnswer k j then F j else E j

end
end AuxSpec

/- SixResults -/
namespace AuxSpec.Six
open Matrix Monitor Five
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {d D : ℕ} {γ M V : ℝ} {π : Fin D → ℝ}
theorem corollary6 (dim : d = D+2) (hp : Prior π) (hD : 2 ≤ D) (hg : 0 < γ) :
    let p := low π hD
    let q := nextPr π hD
    let a := Phi (game d γ) 2 0
    let g := optimum (game d γ) π 0
    LeastEnvelope a p q g ∧
    (∀ V ∈ Set.Icc (0:ℝ) 1, g V = hullValue a p q V ∧ (p+q ≤ V → g V = 1)) ∧
    ((∃ V ∈ Set.Icc (0:ℝ) 1, ∀ s ∈ withoutThree d γ π V, s < g V) ↔
      (1/8)/(7/8-a) < q/p) ∧
    (∀ V ∈ Set.Icc (0:ℝ) 1, let θ := min 1 ((D:ℝ)*V/2)
      optimum (game d γ) (uniform D) 0 V = (1-θ)*a+θ) := by
  exact Birrell.Six.corollary6 dim hp hD hg

theorem proposition7 (dim : d = D+2) (hp : Prior π) (hg : 0 < γ)
    (hm : M ∈ Set.Icc (0:ℝ) 1) (hv : V ∈ Set.Icc (0:ℝ) 1) :
    (d = 3 →
      (V < 1 → optimum (game d γ) π M V =
        (1-V)*Phi (game d γ) 2 (min 1 (M/(1-V))) + (7/8)*V) ∧
      (optimum (game d γ) π M V = 7/8 ↔ 1 ≤ 4*M+V)) ∧
    (∀ hD : 2 ≤ D,
      (optimum (game d γ) π M V = 1 ↔
        max 0 (max ((2-4*M)*low π hD) (low π hD+(1-4*M)*nextPr π hD)) ≤ V) ∧
      (optimum (game d γ) (uniform D) M V = 1 ↔ 2 ≤ 4*M+D*V)) := by
  exact Birrell.Six.proposition7 dim hp hg hm hv

end
end AuxSpec.Six

/- EightLottery -/
namespace AuxSpec.Eight
open Matrix Monitor Five Six
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {d D k : ℕ} {γ M V θ y : ℝ}
def twoValue (d : ℕ) (γ θ y : ℝ) := θ+(1-θ)*Phi (game d γ) 2 y

def noThreeScores (d D : ℕ) (γ M V : ℝ) : Set ℝ :=
  {s | ∃ w x, Admissible (uniform D) M V w x ∧ (∀ t, t.val = 1 → w t = 0) ∧
    s = ∑ t : Fin (D+1), w t * Phi (game d γ) (d-D+t.val) (x t)}

end
end AuxSpec.Eight

/- EightSlope -/
namespace AuxSpec.Eight
open Matrix Monitor Five Six
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {d : ℕ} {γ y b : ℝ}
def Supports (d : ℕ) (γ y b : ℝ) : Prop :=
  ∀ x ∈ Set.Icc (0:ℝ) 1, Phi (game d γ) 2 x ≤ Phi (game d γ) 2 y + b*(x-y)

end
end AuxSpec.Eight

/- EightTheorem -/
namespace AuxSpec.Eight
open Matrix Monitor Five Six
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {d D : ℕ} {γ M V θ y b : ℝ}
theorem theorem8 (dim : d = D+2) (hd : 4 ≤ d) (hg : 0 < γ)
    (hm : M ∈ Set.Icc (0:ℝ) 1) (hv : V ∈ Set.Icc (0:ℝ) 1)
    (lt : (D:ℝ)*V/2 < 1) :
    let θ := (D:ℝ)*V/2
    let y := M/(1-θ)
    (y ∈ Set.Icc (0:ℝ) (21/1000) →
      optimum (game d γ) (uniform D) M V = θ+(1-θ)*Phi (game d γ) 2 y) ∧
    (y ∈ Set.Ioo (0:ℝ) 1 →
      (∃ b : ℝ, 19/20 ≤ b ∧ ∀ x ∈ Set.Icc (0:ℝ) 1,
        Phi (game d γ) 2 x ≤ Phi (game d γ) 2 y + b*(x-y)) →
      optimum (game d γ) (uniform D) M V = θ+(1-θ)*Phi (game d γ) 2 y) := by
  exact Birrell.Eight.theorem8 dim hd hg hm hv lt

theorem full_auxiliary_budget (dim : d = D+2) (hd : 4 ≤ d) (hg : 0 ≤ γ)
    (hm : 0 ≤ M) (hv : 0 ≤ V) (ht : 1 ≤ (D:ℝ)*V/2) :
    optimum (game d γ) (uniform D) M V = 1 := by
  exact Birrell.Eight.full_auxiliary_budget dim hd hg hm hv ht

end
end AuxSpec.Eight

/- EightStrict -/
namespace AuxSpec.Eight
open Matrix Monitor Five Six
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {d : ℕ} {γ a b p x : ℝ}
theorem strict_intercept (hd : 4 ≤ d) (hb : 0 ≤ b) (h : PlaneLine d γ a b) :
    7795/10000 < a := by
  exact Birrell.Eight.strict_intercept hd hb h

theorem middle_strict (hd : 4 ≤ d) (hg : 0 ≤ γ) (hb : 19/20 ≤ b)
    (h : PlaneLine d γ a b) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    Phi (game d γ) 3 x < (1+a)/2+b*x := by
  exact Birrell.Eight.middle_strict hd hg hb h hx

end
end AuxSpec.Eight

/- EightActive -/
namespace AuxSpec.Eight
open Matrix Monitor Five Six
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {d D : ℕ} {γ a b M V θ y : ℝ} {w x : Fin (D+1) → ℝ}
def Weights24 (w : Fin (D+1) → ℝ) (θ : ℝ) : Prop :=
  w 0 = 1-θ ∧ (∀ t, t.val = 2 → w t = θ) ∧
    (∀ t, t.val ≠ 0 → t.val ≠ 2 → w t = 0)

end
end AuxSpec.Eight

/- EightExample -/
namespace AuxSpec.Eight
open Monitor Five
noncomputable section
theorem example_score :
    equalOverlap (1/5) = 1/2+4/15+Real.sqrt (4/75) := by
  exact Birrell.Eight.example_score

theorem example_lower : 9976067/10000000 < equalOverlap (1/5) := by
  exact Birrell.Eight.example_lower

end
end AuxSpec.Eight

/- EightRestricted -/
namespace AuxSpec.Eight
open Matrix Monitor Five Six
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {d D : ℕ} {γ M V θ y : ℝ}
theorem restricted_maximum (dim : d = D+2) (hd : 4 ≤ d) (hg : 0 ≤ γ)
    (ht : θ ∈ Set.Ico (0:ℝ) 1) (htv : θ = D*V/2)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hm : M = (1-θ)*y) :
    IsGreatest (noThreeScores d D γ M V) (twoValue d γ θ y) := by
  exact Birrell.Eight.restricted_maximum dim hd hg ht htv hy hm

end
end AuxSpec.Eight

/- EightCounterexample -/
namespace AuxSpec.Eight
open Matrix Monitor Five Six
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {γ : ℝ}
theorem example_plane_bound (hg : 0 ≤ γ) :
    twoValue 4 γ (1/2) (2/5) ≤ 3/4+Real.sqrt (73/75)/4 ∧
    3/4+Real.sqrt (73/75)/4 < 996645/1000000 ∧
    3/4+Real.sqrt (73/75)/4 < 3/4+Real.sqrt (44/45)/4 ∧
    3/4+Real.sqrt (44/45)/4 < 997207/1000000 := by
  exact Birrell.Eight.example_plane_bound hg

theorem example_restricted (hg : 0 ≤ γ) :
    IsGreatest (noThreeScores 4 2 γ (1/5) (1/2)) (twoValue 4 γ (1/2) (2/5)) := by
  exact Birrell.Eight.example_restricted hg

theorem example_gap (hg : 0 ≤ γ) :
    9617/10000000 <
      optimum (game 4 γ) (uniform 2) (1/5) (1/2) - twoValue 4 γ (1/2) (2/5) := by
  exact Birrell.Eight.example_gap hg

theorem rank_three_necessary (hg : 0 < γ) {w x : Fin 3 → ℝ}
    (ha : Admissible (uniform 2) (1/5) (1/2) w x)
    (he : optimum (game 4 γ) (uniform 2) (1/5) (1/2) =
      ∑ t : Fin 3, w t * Phi (game 4 γ) (2+t.val) (x t)) :
    0 < w 1 := by
  exact Birrell.Eight.rank_three_necessary hg ha he

end
end AuxSpec.Eight

/- EightRanks -/
namespace AuxSpec.Eight
open Matrix Monitor Five Six
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {d D : ℕ} {γ M V θ y : ℝ} {w x : Fin (D+1) → ℝ}
theorem theorem8_ranks (dim : d = D+2) (hd : 4 ≤ d) (hg : 0 < γ)
    (hm : M ∈ Set.Icc (0:ℝ) 1) (hv : V ∈ Set.Icc (0:ℝ) 1)
    (lt : (D:ℝ)*V/2 < 1) :
    let θ := (D:ℝ)*V/2
    let y := M/(1-θ)
    (y ∈ Set.Icc (0:ℝ) (21/1000) ∨
      (y ∈ Set.Ioo (0:ℝ) 1 ∧ ∃ b : ℝ, 19/20 ≤ b ∧ Supports d γ y b)) →
    ∀ w x, Admissible (uniform D) M V w x →
      (∑ i, w i*Phi (game d γ) (d-D+i.val) (x i)) = optimum (game d γ) (uniform D) M V →
      Weights24 w θ := by
  exact Birrell.Eight.theorem8_ranks dim hd hg hm hv lt

end
end AuxSpec.Eight

/- EqualityAxis -/
namespace AuxSpec
open Matrix
def AxisLetter (ρ : Fin 4 → M 3 3) (k : Fin 4) : Prop :=
  ∀ i : Fin 4, i ≠ k → ρ k * ρ i = 0

end AuxSpec

/- EqualityOrbit -/
namespace AuxSpec
open Matrix
open scoped ComplexOrder MatrixOrder
noncomputable section
def trineAxis : M 3 3 := of fun _ _ => 1/3

def trineRay (j : Fin 3) : M 3 3 := of fun a b =>
  if a = j ∨ b = j then 0 else if a = b then 1/2 else -(1/2)

def trineState (j : Fin 3) := 1 - trineAxis - trineRay j

end
end AuxSpec

/- EqualityClassification -/
namespace AuxSpec
open Matrix
noncomputable section
variable {ρ : Fin 4 → M 3 3} {E F : Fin 3 → M 3 3}
theorem unique_binary_effects {G H : Fin 3 → M 3 3}
    (hρ : ∀ i, Density (ρ i)) (he : ∀ j, BinaryEffects (E j) (F j))
    (eq : paperSuccess ρ E F = 7/8) (hg : ∀ j, BinaryEffects (G j) (H j))
    (eq' : paperSuccess ρ G H = 7/8) : E = G ∧ F = H := by
  exact Birrell.unique_binary_effects hρ he eq hg eq'

def StandardStrategy (ρ : Fin 4 → M 3 3) (E F : Fin 3 → M 3 3) : Prop :=
  ∃ (k : Fin 4) (W : unitary (M 3 3)),
    ρ k = (W : M 3 3) * trineAxis * (W : M 3 3)ᴴ ∧
    (∀ j : Fin 3, ρ (relabel k j.succ) = (W : M 3 3) * trineState j * (W : M 3 3)ᴴ) ∧
    (∀ j : Fin 3, orient k E F j = (W : M 3 3) * (1 - trineRay j) * (W : M 3 3)ᴴ) ∧
    (∀ j : Fin 3, orient k F E j = (W : M 3 3) * trineRay j * (W : M 3 3)ᴴ)

theorem theorem3_equality (hρ : ∀ i, Density (ρ i)) (he : ∀ j, BinaryEffects (E j) (F j)) :
    paperSuccess ρ E F = 7/8 ↔ StandardStrategy ρ E F := by
  exact Birrell.theorem3_equality hρ he

end
end AuxSpec

/- EqualitySeeds -/
namespace AuxSpec
open Matrix MeasureTheory Filter
noncomputable section
variable {Ω : Type} {ρ : Ω → Fin 4 → M 3 3} {E F : Ω → Fin 3 → M 3 3}
variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem theorem3_ae
    (hρ : ∀ᵐ x ∂μ, ∀ i, Density (ρ x i))
    (he : ∀ᵐ x ∂μ, ∀ j, BinaryEffects (E x j) (F x j)) :
    (∫ x, paperSuccess (ρ x) (E x) (F x) ∂μ) = 7/8 ↔
      ∀ᵐ x ∂μ, StandardStrategy (ρ x) (E x) (F x) := by
  exact Birrell.theorem3_ae hρ he

theorem theorem3_unique_ae
    (hρ : ∀ᵐ x ∂μ, ∀ i, Density (ρ x i))
    (he : ∀ᵐ x ∂μ, ∀ j, BinaryEffects (E x j) (F x j))
    (eq : (∫ x, paperSuccess (ρ x) (E x) (F x) ∂μ) = 7/8) :
    ∀ᵐ x ∂μ, (∀ i, RayProjector (ρ x i)) ∧ (∃! k, AxisLetter (ρ x) k) ∧
      ∀ G H : Fin 3 → M 3 3, (∀ j, BinaryEffects (G j) (H j)) →
        paperSuccess (ρ x) G H = 7/8 → E x = G ∧ F x = H := by
  exact Birrell.theorem3_unique_ae hρ he eq

end
end AuxSpec

/- StatApprox -/
namespace AuxSpec.Stat
open Cal MeasureTheory Filter
noncomputable section
variable {ι : Type} [Fintype ι] {w z : ι → ℝ} {s Δ c : ℝ}
def cdf (w z : ι → ℝ) (x : ℝ) := ∑ i, if z i ≤ x then w i else 0

end
end AuxSpec.Stat

/- StatSample -/
namespace AuxSpec.Stat
open Cal MeasureTheory Filter
noncomputable section
variable {n : ℕ} {P : Plan n}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℋ : MeasurableSpace Ω}
abbrev Branch (n : ℕ) := Fin (n+1)

def tag (J : Ω → Branch n) (j : Branch n) (ω : Ω) : ℝ := if J ω = j then 1 else 0

structure Sample (μ : Measure Ω) (ℋ : MeasurableSpace Ω) (P : Plan n)
    (J : Ω → Branch n) (X : Ω → ℝ) (u : Branch n → Ω → ℝ) : Prop where
  itag : ∀ j, Integrable (tag J j) μ
  iloss : ∀ j, Integrable (tag J j * X) μ
  prob : ∀ j, μ[tag J j | ℋ] =ᵐ[μ] fun _ => P.freq j
  mean : ∀ j, μ[tag J j * X | ℋ] =ᵐ[μ] P.freq j • u j

end
end AuxSpec.Stat

/- StatCapital -/
namespace AuxSpec.Stat
open Cal MeasureTheory Filter
noncomputable section
variable {n : ℕ} {P : Plan n}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def factor (P : Plan n) (J : ℕ → Ω → Branch n) (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :=
  P.G (J t ω) (X t ω)

def wealth (F : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) := ∏ s ∈ Finset.range t, F s ω

variable {J : ℕ → Ω → Branch n} {X : ℕ → Ω → ℝ}
    {u : ℕ → Branch n → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
structure Protocol (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (P : Plan n)
    (J : ℕ → Ω → Branch n) (X : ℕ → Ω → ℝ) (u : ℕ → Branch n → Ω → ℝ) : Prop where
  valid : P.Valid
  recorded : ∀ t, StronglyMeasurable[ℱ (t+1)] (factor P J X t)
  bounded : ∀ t ω, X t ω ∈ Set.Icc (0:ℝ) 1
  sample : ∀ t, Sample μ (ℱ t) P (J t) (X t) (u t)
  null : ∀ t, ∀ᵐ ω ∂μ, P.threshold ≤ ∑ j, P.weight j * u t j ω

end
end AuxSpec.Stat

/- StatPower -/
namespace AuxSpec.Stat
open Cal
noncomputable section
variable {n : ℕ} (P : Plan n)
abbrev Endpoint (n : ℕ) := Fin (n+1) × Bool

def endpointMass (i : Endpoint n) : ℝ :=
  P.freq i.1 * (if i.2 then P.target i.1 else 1 - P.target i.1)

def endpointG (i : Endpoint n) : ℝ :=
  P.G i.1 (if i.2 then 1 else 0)

end
end AuxSpec.Stat

/- StatPowerBound -/
namespace AuxSpec.Stat
open Cal MeasureTheory
noncomputable section
variable {n : ℕ} {P : Plan n}
def splitLoss (j : Fin (n+1)) (x : ℝ) (i : Endpoint n) : ℝ :=
  if j = i.1 then (if i.2 then x else 1-x) else 0

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {J : ℕ → Ω → Fin (n+1)} {X : ℕ → Ω → ℝ}
def capital (P : Plan n) (J : ℕ → Ω → Fin (n+1)) (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :=
  ∏ k ∈ Finset.range t, P.G (J k ω) (X k ω)

structure PowerLaw (μ : Measure Ω) (P : Plan n) (J : ℕ → Ω → Fin (n+1))
    (X : ℕ → Ω → ℝ) : Prop where
  valid : P.Valid
  target : ∀ j, P.target j ∈ Set.Icc (0:ℝ) 1
  range : ∀ k, ∀ᵐ ω ∂μ, X k ω ∈ Set.Icc (0:ℝ) 1
  measured : ∀ t, Measurable (capital P J X t)
  splitIntegrable : ∀ t i, Integrable (fun ω => splitLoss (J t ω) (X t ω) i) μ
  fresh : ∀ t i (g : ℝ → ℝ), Measurable g →
    Integrable (fun ω => g (capital P J X t ω)) μ →
    (∫ ω, splitLoss (J t ω) (X t ω) i * g (capital P J X t ω) ∂μ) =
      endpointMass P i * (∫ ω, g (capital P J X t ω) ∂μ)

def survives (P : Plan n) (J : ℕ → Ω → Fin (n+1)) (X : ℕ → Ω → ℝ)
    (α : ℝ) (N : ℕ) : Set Ω := {ω | ∀ k : ℕ, k ≤ N → capital P J X k ω < 1/α}

end
end AuxSpec.Stat

/- StatTilt -/
namespace AuxSpec.Stat
open Cal MeasureTheory Filter
noncomputable section
variable {ι : Type} [Fintype ι] {r g : ι → ℝ} {N : ℕ}
def logSum (g : ι → ℝ) (x : Fin N → ι) := ∑ i, Real.log (g (x i))

def tiltK (r g : ι → ℝ) (τ : ℝ) := ∑ j, r j * Real.exp (-τ * Real.log (g j))

def tilt (r g : ι → ℝ) (τ : ℝ) (j : ι) :=
  r j * Real.exp (-τ * Real.log (g j)) / tiltK r g τ

open scoped Classical in
theorem estimator_mean (hr : ∀ j, 0 ≤ r j) (one : ∑ j, r j = 1)
    (g : ι → ℝ) (τ H : ℝ) (N : ℕ) :
    (∑ x : Fin N → ι, pathMass (tilt r g τ) x *
      (if NoCross g H x then tiltK r g τ ^ N * Real.exp (τ * logSum g x) else 0)) =
      miss r g H N := by
  exact Birrell.Stat.estimator_mean hr one g τ H N

def markovScale (r g : ι → ℝ) (α : ℝ) (N : ℕ) :=
  Real.sqrt (1/α) * (inverseMoment r g)^N

end
end AuxSpec.Stat

/- StatConcentration -/
namespace AuxSpec.Stat
open Cal MeasureTheory Filter
noncomputable section
variable {ι : Type} [Fintype ι] {r g : ι → ℝ} {N : ℕ} {α : ℝ}
def meanLog (r g : ι → ℝ) := ∑ i, r i * Real.log (g i)

def logVar (r g : ι → ℝ) := ∑ i, r i * (Real.log (g i) - meanLog r g)^2

def logScale (r g : ι → ℝ) (N : ℕ) := Real.sqrt N * Real.sqrt (logVar r g)

def deltaBE (r g : ι → ℝ) (N : ℕ) :=
  (∑ i, r i * |Real.log (g i) - meanLog r g|^3) /
    (2 * logVar r g * logScale r g N)

def refined (r g : ι → ℝ) (α : ℝ) (N : ℕ) (area : ℝ) :=
  let q := tilt r g (1/2)
  markovScale r g α N *
    (area / (logScale q g N * Real.sqrt (2*Real.pi)) + 2*deltaBE q g N)

end
end AuxSpec.Stat

/- StatDesign -/
namespace AuxSpec.Stat
open Cal Ten
noncomputable section
def baseline3 : Plan 3 where
  freq := ![0.76,0.11,0.115,0.015]
  weight := ![1,4*(2/5),B 6.259 0.1,C (0.876-0.782533) 0.2]
  target := ![0.21406,0.001,0.00005,0.003]
  threshold := 1-A 0.782533 6.259 (0.876-0.782533) 0.1 0.2 0.000001 0.0001
  stake := 0.0024

def baseline8 : Plan 3 where
  freq := ![0.75,0.09,0.12,0.04]
  weight := ![1,4*(2/5),B 6.259 0.1,C (3*(1-0.782533)) 0.05]
  target := ![0.21406,0.001,0.0001,0.0005]
  threshold := 1-A 0.782533 6.259 (3*(1-0.782533)) 0.1 0.05 0.000001 0.000001
  stake := 0.0015

def revised8 : Plan 3 where
  freq := ![0.78,0.098,0.092,0.030]
  weight := ![1,4*(2/5),B 4.057 0.09,C (3*(1-0.782595)) 0.043]
  target := ![0.21406,0.001,0.0001,0.0005]
  threshold := 1-A 0.782595 4.057 (3*(1-0.782595)) 0.09 0.043 0.000001 0.000001
  stake := 0.00215

end
end AuxSpec.Stat

/- StatDesignNull -/
namespace AuxSpec.Stat
open Cal Ten
noncomputable section
open MeasureTheory Five
variable {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m v T g p : Ω → ℝ} {ℋ : MeasurableSpace Ω}
theorem baseline3_null (hn : 3 ≤ n) (hist : ℋ ≤ mΩ)
    (im : Integrable m μ) (iv : Integrable v μ) (iT : Integrable T μ)
    (ig : Integrable g μ) (ip : Integrable p μ)
    (trial : ∀ᵐ i ∂μ, Trial n 3 1 0.4 (m i) (v i) (T i) (g i) (p i))
    (cg : ∀ᵐ i ∂μ, μ[g | ℋ] i ≤ 0.000001) (cp : ∀ᵐ i ∂μ, μ[p | ℋ] i ≤ 0.0001)
    {loss : Ω → Fin 4 → ℝ}
    (score : ∀ᵐ i ∂μ, 1-loss i 0-1.6*loss i 1 ≤ μ[T | ℋ] i)
    (game : ∀ᵐ i ∂μ, μ[m | ℋ] i ≤ loss i 2) (aux : ∀ᵐ i ∂μ, μ[v | ℋ] i ≤ loss i 3)
    (nn : ∀ᵐ i ∂μ, 0 ≤ loss i 3)
    : ∀ᵐ i ∂μ, baseline3.threshold ≤ ∑ j, baseline3.weight j * loss i j := by
  exact Birrell.Stat.baseline3_null (mΩ := mΩ) (μ := μ) hn hist im iv iT ig ip trial cg cp score game aux nn

theorem baseline8_null (hn : 8 ≤ n) (hist : ℋ ≤ mΩ)
    (im : Integrable m μ) (iv : Integrable v μ) (iT : Integrable T μ)
    (ig : Integrable g μ) (ip : Integrable p μ)
    (trial : ∀ᵐ i ∂μ, Trial n 8 6 0.4 (m i) (v i) (T i) (g i) (p i))
    (cg : ∀ᵐ i ∂μ, μ[g | ℋ] i ≤ 0.000001) (cp : ∀ᵐ i ∂μ, μ[p | ℋ] i ≤ 0.000001)
    {loss : Ω → Fin 4 → ℝ}
    (score : ∀ᵐ i ∂μ, 1-loss i 0-1.6*loss i 1 ≤ μ[T | ℋ] i)
    (game : ∀ᵐ i ∂μ, μ[m | ℋ] i ≤ loss i 2) (aux : ∀ᵐ i ∂μ, μ[v | ℋ] i ≤ loss i 3)
    : ∀ᵐ i ∂μ, baseline8.threshold ≤ ∑ j, baseline8.weight j * loss i j := by
  exact Birrell.Stat.baseline8_null (mΩ := mΩ) (μ := μ) hn hist im iv iT ig ip trial cg cp score game aux

theorem revised8_null (hn : 8 ≤ n) (hist : ℋ ≤ mΩ)
    (im : Integrable m μ) (iv : Integrable v μ) (iT : Integrable T μ)
    (ig : Integrable g μ) (ip : Integrable p μ)
    (trial : ∀ᵐ i ∂μ, Trial n 8 6 0.4 (m i) (v i) (T i) (g i) (p i))
    (cg : ∀ᵐ i ∂μ, μ[g | ℋ] i ≤ 0.000001) (cp : ∀ᵐ i ∂μ, μ[p | ℋ] i ≤ 0.000001)
    {loss : Ω → Fin 4 → ℝ}
    (score : ∀ᵐ i ∂μ, 1-loss i 0-1.6*loss i 1 ≤ μ[T | ℋ] i)
    (game : ∀ᵐ i ∂μ, μ[m | ℋ] i ≤ loss i 2) (aux : ∀ᵐ i ∂μ, μ[v | ℋ] i ≤ loss i 3)
    : ∀ᵐ i ∂μ, revised8.threshold ≤ ∑ j, revised8.weight j * loss i j := by
  exact Birrell.Stat.revised8_null (mΩ := mΩ) (μ := μ) hn hist im iv iT ig ip trial cg cp score game aux

theorem revised_null (hn : 3 ≤ n) (hist : ℋ ≤ mΩ)
    (im : Integrable m μ) (iv : Integrable v μ) (iT : Integrable T μ)
    (ig : Integrable g μ) (ip : Integrable p μ)
    (trial : ∀ᵐ i ∂μ, Trial n 3 1 0.4 (m i) (v i) (T i) (g i) (p i))
    (cg : ∀ᵐ i ∂μ, μ[g | ℋ] i ≤ 0.000001) (cp : ∀ᵐ i ∂μ, μ[p | ℋ] i ≤ 0.0001)
    {loss : Ω → Fin 4 → ℝ}
    (score : ∀ᵐ i ∂μ, 1-loss i 0-1.6*loss i 1 ≤ μ[T | ℋ] i)
    (game : ∀ᵐ i ∂μ, μ[m | ℋ] i ≤ loss i 2) (aux : ∀ᵐ i ∂μ, μ[v | ℋ] i ≤ loss i 3)
    : ∀ᵐ i ∂μ, revised.threshold ≤ ∑ j, revised.weight j * loss i j := by
  exact Birrell.Stat.revised_null (mΩ := mΩ) (μ := μ) hn hist im iv iT ig ip trial cg cp score game aux

theorem audited_null (hn : 3 ≤ n) (hist : ℋ ≤ mΩ)
    (im : Integrable m μ) (iv : Integrable v μ) (iT : Integrable T μ)
    (ig : Integrable g μ) (ip : Integrable p μ)
    (trial : ∀ᵐ i ∂μ, Audited n 3 1 0.4 0.8 (m i) (v i) (T i) (g i) (p i))
    {loss : Ω → Fin 6 → ℝ}
    (score : ∀ᵐ i ∂μ, 1-loss i 0-1.6*loss i 1 ≤ μ[T | ℋ] i)
    (game : ∀ᵐ i ∂μ, μ[m | ℋ] i ≤ loss i 2) (aux : ∀ᵐ i ∂μ, μ[v | ℋ] i ≤ loss i 3)
    (ag : ∀ᵐ i ∂μ, μ[g | ℋ] i ≤ loss i 4) (ap : ∀ᵐ i ∂μ, μ[p | ℋ] i ≤ loss i 5)
    : ∀ᵐ i ∂μ, audited.threshold ≤ ∑ j, audited.weight j * loss i j := by
  exact Birrell.Stat.audited_null (mΩ := mΩ) (μ := μ) hn hist im iv iT ig ip trial score game aux ag ap

end
end AuxSpec.Stat

/- StatDraw -/
namespace AuxSpec.Stat
open Cal MeasureTheory Filter
noncomputable section
variable {n : ℕ} {P : Plan n}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℋ : MeasurableSpace Ω}
def classMass (P : Plan n) (aux : Branch n → Bool) (j : Branch n) :=
  ∑ k, if aux k = aux j then P.freq k else 0

def draw (P : Plan n) (aux : Branch n → Bool) (j : Branch n) (L Q : ℕ) :=
  classMass P aux j / L * (P.freq j / classMass P aux j) / Q

omit [IsProbabilityMeasure μ] in
theorem sample_of_draws {J : Ω → Branch n} {X : Ω → ℝ}
    (v : P.Valid) (aux : Branch n → Bool) (L : Bool → ℕ) (Q : Branch n → ℕ)
    (hl : ∀ c, 0 < L c) (hq : ∀ j, 0 < Q j)
    (piece q : (j : Branch n) → (Fin (L (aux j)) × Fin (Q j)) → Ω → ℝ)
    (splitTag : ∀ j, tag J j = ∑ i, piece j i)
    (it : ∀ j i, Integrable (piece j i) μ)
    (ix : ∀ j i, Integrable (piece j i * X) μ)
    (fresh : ∀ j i, μ[piece j i | ℋ] =ᵐ[μ] fun _ => draw P aux j (L (aux j)) (Q j))
    (outcome : ∀ j i, μ[piece j i * X | ℋ] =ᵐ[μ]
      fun ω => draw P aux j (L (aux j)) (Q j) * q j i ω) :
    Sample μ ℋ P J X (fun j ω => (∑ i, q j i ω) / L (aux j) / Q j) := by
  have h := Birrell.Stat.sample_of_draws (mΩ := mΩ) (μ := μ) (ℋ := ℋ) (X := X) (J := J) v aux L Q hl hq piece q splitTag it ix fresh outcome
  exact ⟨h.itag,h.iloss,h.prob,h.mean⟩

end
end AuxSpec.Stat

/- StatInvalid -/
namespace AuxSpec.Stat
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {n D : ℕ} {ρ I E F : M n n} {c : ℝ}
def fill (E I : M n n) (x : ℝ) := E + (x : ℂ) • I

def pad (k : Fin 4) (L : Fin 4 → M n n) (I : M n n) (j : Fin 4) :=
  fill (L j) I (if j = k then 0 else 1/3)

variable {L : Fin 4 → M n n} {k : Fin 4}
theorem stochastic_completion {H : Fin 3 → M n n} {w : Fin 3 → Fin 4 → ℝ}
    {v : Fin 3 → ℝ} (h : ∀ j, (H j).PosSemidef) (total : ∑ j, H j = 1)
    (hw : ∀ j i, 0 ≤ w j i) (hv : ∀ j, 0 ≤ v j)
    (row : ∀ j, (∑ i, w j i) + v j = 1) (k : Fin 4) :
    let bad := ∑ j, (v j : ℂ) • H j
    bad.PosSemidef ∧ Simulated (pad k (process H w) bad) := by
  exact Birrell.Stat.stochastic_completion h total hw hv row k

end
end AuxSpec.Stat

/- StatNormal -/
namespace AuxSpec.Stat
open Cal MeasureTheory Filter
noncomputable section
def density (x : ℝ) := Real.exp (-(x^2)/2) / Real.sqrt (2*Real.pi)

structure NormalRef (Φ : ℝ → ℝ) : Prop where
  nn : ∀ x, 0 ≤ Φ x
  deriv : ∀ x, HasDerivAt Φ (density x) x

end
end AuxSpec.Stat

/- StatShort -/
namespace AuxSpec.Stat
open Cal MeasureTheory Filter
noncomputable section
variable {ι : Type} [Fintype ι] {r g : ι → ℝ} {N m : ℕ} {α : ℝ} {Φ : ℝ → ℝ}
def correction (r g : ι → ℝ) (h : ℝ) (N : ℕ) :=
  Real.exp (-2*h) * (max 1 (∑ j, r j * (g j)⁻¹ ^ 2))^N

end
end AuxSpec.Stat

/- StatVille -/
namespace AuxSpec.Stat
open Cal MeasureTheory Filter
noncomputable section
variable {n : ℕ} {P : Plan n}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ℱ : Filtration ℕ mΩ} {Y : ℕ → Ω → ℝ}
theorem anytime (s : Supermartingale Y ℱ μ) (start : ∀ ω, Y 0 ω = 1)
    (nn : ∀ t ω, 0 ≤ Y t ω) {α : ℝ} (ha : 0 < α) :
    μ.real {ω | ∃ t, 1/α ≤ Y t ω} ≤ α := by
  exact Birrell.Stat.anytime s start nn ha

theorem Protocol.validity {J : ℕ → Ω → Branch n} {X : ℕ → Ω → ℝ}
    {u : ℕ → Branch n → Ω → ℝ} (h : Protocol μ ℱ P J X u)
    {α : ℝ} (ha : 0 < α) :
    μ.real {ω | ∃ t, 1/α ≤ wealth (factor P J X) t ω} ≤ α := by
  exact Birrell.Stat.Protocol.validity (u := u) ⟨h.valid,h.recorded,h.bounded,
    fun t => ⟨(h.sample t).itag,(h.sample t).iloss,(h.sample t).prob,(h.sample t).mean⟩,h.null⟩ ha

end
end AuxSpec.Stat

/- StatEnclosure -/
namespace AuxSpec.Stat
open Cal MeasureTheory Filter
noncomputable section
variable {ι : Type} [Fintype ι] {r w g : ι → ℝ} {N : ℕ}
    {l u v d s : ℝ}
structure RefinedCertificate (r g : ι → ℝ) (N : ℕ) (E B : ℝ) : Prop where
  variance : 0 < logVar (tilt r g (1/2)) g
  scale : 0 < logScale (tilt r g (1/2)) g N
  endpoint : refined r g 0.00001 N 2 < E
  bounded : refined r g 0.00001 N (2 * Real.sqrt 3) < B

structure ShortCertificate (r g : ι → ℝ) (N : ℕ) (a D F : ℝ) : Prop where
  variance : 0 < logVar r g
  scale : 0 < logScale r g N
  margin : a < Real.log (1/0.00001) - 2.6 - N*meanLog r g + 2*logScale r g N
  delta : deltaBE r g N < D
  recover : correction r g 2.6 N < F

end
end AuxSpec.Stat

/- StatRows -/
namespace AuxSpec.Stat
open Cal Ten
noncomputable section
theorem baseline3_short_certificate :
    ShortCertificate (endpointMass baseline3) (endpointG baseline3) 10800000
      0.01881 0.00226947 0.00599215 := by
  have h := Birrell.Stat.baseline3_short_certificate
  exact ⟨h.variance,h.scale,h.margin,h.delta,h.recover⟩

theorem baseline8_short_certificate :
    ShortCertificate (endpointMass baseline8) (endpointG baseline8) 24000000
      0.42234 0.00209217 0.00551657 := by
  have h := Birrell.Stat.baseline8_short_certificate
  exact ⟨h.variance,h.scale,h.margin,h.delta,h.recover⟩

end
end AuxSpec.Stat

/- StatStandard -/
namespace AuxSpec.Stat
open Cal MeasureTheory Filter
noncomputable section
variable {ι : Type} [Fintype ι] {r g : ι → ℝ} {N m : ℕ}
    {Φ : ℝ → ℝ} {E B a D F : ℝ}
def BerryEstimate (r g : ι → ℝ) (N : ℕ) (Φ : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, |cdf (fun x : Fin N → ι => pathMass r x)
    (fun x => (logSum g x - N * meanLog r g) / logScale r g N) t - Φ t| ≤ deltaBE r g N

end
end AuxSpec.Stat

/- StatTable -/
namespace AuxSpec.Stat
open Cal MeasureTheory Filter
noncomputable section
inductive UpperRow : {n : ℕ} → Plan n → ℕ → ℝ → ℝ → ℝ → Prop
  | base3 : UpperRow baseline3 18000000 0.006911 0.001058 0.001814
  | base8 : UpperRow baseline8 40000000 0.009636 0.001499 0.002572
  | rev3 : UpperRow revised 13000000 0.017084 0.002768 0.004721
  | rev8 : UpperRow revised8 20000000 0.019484 0.003135 0.005384
  | long3 : UpperRow revised 14500000 0.005498 0.000844 0.001439
  | long8 : UpperRow revised8 21500000 0.009417 0.001462 0.002510
  | audit : UpperRow audited 23000000 0.005095 0.000976 0.001623

variable {n N m : ℕ} {P : Plan n} {M E B : ℝ} {Φ : ℝ → ℝ}
theorem UpperRow.transfer (row : UpperRow P N M E B) :
    Birrell.Stat.UpperRow P N M E B := by
  cases row with
  | base3 => exact .base3
  | base8 => exact .base8
  | rev3 => exact .rev3
  | rev8 => exact .rev8
  | long3 => exact .long3
  | long8 => exact .long8
  | audit => exact .audit

theorem UpperRow.numbers (row : UpperRow P N M E B) :
    markovScale (endpointMass P) (endpointG P) 0.00001 N < M ∧
    RefinedCertificate (endpointMass P) (endpointG P) N E B := by
  obtain ⟨mark,h⟩ := Birrell.Stat.UpperRow.numbers row.transfer
  exact ⟨mark,h.variance,h.scale,h.endpoint,h.bounded⟩

theorem UpperRow.endpoint (row : UpperRow P N M E B) (norm : NormalRef Φ)
    (be : BerryEstimate (tilt (endpointMass P) (endpointG P) (1/2)) (endpointG P) N Φ) :
    miss (endpointMass P) (endpointG P) (1/0.00001) N < E := by
  exact Birrell.Stat.UpperRow.endpoint row.transfer ⟨norm.nn,norm.deriv⟩ be

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {J : ℕ → Ω → Fin (n+1)} {X : ℕ → Ω → ℝ}
theorem UpperRow.markov (row : UpperRow P N M E B)
    (alt : PowerLaw μ P J X) : μ.real (survives P J X 0.00001 N) < M := by
  exact Birrell.Stat.UpperRow.markov row.transfer
    ⟨alt.valid,alt.target,alt.range,alt.measured,alt.splitIntegrable,alt.fresh⟩

theorem UpperRow.bounded (row : UpperRow P N M E B) (norm : NormalRef Φ)
    (be : BerryEstimate (tilt (endpointMass P) (endpointG P) (1/2)) (endpointG P) N Φ)
    (alt : PowerLaw μ P J X) : μ.real (survives P J X 0.00001 N) < B := by
  exact Birrell.Stat.UpperRow.bounded row.transfer ⟨norm.nn,norm.deriv⟩ be
    ⟨alt.valid,alt.target,alt.range,alt.measured,alt.splitIntegrable,alt.fresh⟩

end
theorem shortened_numbers :
    (5*10800000 = 3*18000000 ∧ 5*24000000 = 3*40000000) ∧
    ShortCertificate (endpointMass baseline3) (endpointG baseline3) 10800000
      0.01881 0.00226947 0.00599215 ∧
    ShortCertificate (endpointMass baseline8) (endpointG baseline8) 24000000
      0.42234 0.00209217 0.00551657 ∧
    (0.01333:ℝ) < 0.0215963 - 0.00226947 - 0.00599215 ∧
    (0.01398:ℝ) < 0.0215963 - 0.00209217 - 0.00551657 := by
  obtain ⟨counts,_,_,rest⟩ := Birrell.Stat.shortened_numbers
  exact ⟨counts,baseline3_short_certificate,baseline8_short_certificate,rest⟩

theorem baseline3_short_miss (norm : NormalRef Φ)
    (be : BerryEstimate (endpointMass baseline3) (endpointG baseline3) 10800000 Φ)
    (hm : m ≤ 10800000) :
    0.01333 < miss (endpointMass baseline3) (endpointG baseline3) (1/0.00001) m := by
  exact Birrell.Stat.baseline3_short_miss ⟨norm.nn,norm.deriv⟩ be hm

theorem baseline8_short_miss (norm : NormalRef Φ)
    (be : BerryEstimate (endpointMass baseline8) (endpointG baseline8) 24000000 Φ)
    (hm : m ≤ 24000000) :
    0.01398 < miss (endpointMass baseline8) (endpointG baseline8) (1/0.00001) m := by
  exact Birrell.Stat.baseline8_short_miss ⟨norm.nn,norm.deriv⟩ be hm

end
end AuxSpec.Stat

/- TritBase -/
namespace AuxSpec.Trit
noncomputable section
abbrev Table := Fin 4 → Fin 3 → ℝ

abbrev Encoder := Fin 4 → Fin 3

abbrev Decoder := Fin 3 → Fin 3 → Bool

def play (a : Encoder) (b : Decoder) : Table :=
  fun i j => if b (a i) j then 1 else 0

def vertices : Set Table := Set.range (fun x : Encoder × Decoder => play x.1 x.2)

def poly := convexHull ℝ vertices

def col (j : Fin 3) (P : Table) : ℝ := ∑ i, Decode.signD j i * P i j

theorem col_add (j : Fin 3) (P Q : Table) : col j (P + Q) = col j P + col j Q := by
  simp [col, mul_add, Finset.sum_add_distrib]

theorem col_smul (j : Fin 3) (r : ℝ) (P : Table) : col j (r • P) = r * col j P := by
  simp [col, Finset.mul_sum, mul_left_comm]

def W : Table →ₗ[ℝ] ℝ where
  toFun P := ∑ j, col j P
  map_add' P Q := by simp [col_add, Finset.sum_add_distrib]
  map_smul' r P := by simp [col_smul, Finset.mul_sum]

def success (P : Table) : ℝ :=
  (∑ i, ∑ j, if Decode.signD j i = 1 then P i j else 1 - P i j) / 12

def face : Set Table := {P ∈ poly | W P = 4}

end
end AuxSpec.Trit

/- TritResults -/
namespace AuxSpec.Trit
open Module
noncomputable section
theorem facet :
    IsExposed ℝ poly face ∧ face.Nonempty ∧ face ⊂ poly ∧
    finrank ℝ (vectorSpan ℝ poly) = 12 ∧ finrank ℝ (vectorSpan ℝ face) = 11 := by
  exact Birrell.Trit.facet

theorem classical_trit :
    (∀ P : Table, W P = 12 * success P - 6) ∧
    IsGreatest (success '' poly) (5/6) ∧ IsGreatest (W '' poly) 4 ∧
    IsExposed ℝ poly face ∧ (∀ P : Table, P ∈ affineSpan ℝ face ↔ W P = 4) ∧
    finrank ℝ (vectorSpan ℝ poly) = 12 ∧ finrank ℝ (vectorSpan ℝ face) = 11 := by
  exact Birrell.Trit.classical_trit

end
end AuxSpec.Trit

/- At the reader guide's monitor budgets, the penalized score alone is
attainable, but every such simulation has a strictly larger match rate. -/
namespace AuxSpec.Nine
theorem guideExample :
    (∃ p L, Play 4 2 0 0.00680 p L ∧ p-L/5 = 0.78514) ∧
    (∀ p L, Play 4 2 0 0.00680 p L → p-L/5 = 0.78514 →
      312423/310000000 ≤ L/4) ∧
    (0.001 : ℝ) < 312423/310000000 := by
  refine ⟨?_,?_,by norm_num⟩
  · obtain ⟨p,L,h,e⟩ := strip_lower (d:=4) (D:=2) (m:=0) (v:=0.00680)
      rfl (by decide) le_rfl (by norm_num) (by norm_num [theta]) (by norm_num [theta])
    refine ⟨p,L,h,?_⟩
    rw [e]
    norm_num [T0,p0,L0]
  · intro p L h e
    have z := Play.line (d:=4) (D:=2) rfl (by decide) h
      (by norm_num : (0:ℝ) < 0.386) (by norm_num : (0.782914:ℝ) < 1)
      (by norm_num : (19:ℝ)/20 ≤ 2.954) (strip_line (d:=4) (by decide))
    norm_num [theta] at z
    linarith only [z,e]
end AuxSpec.Nine
