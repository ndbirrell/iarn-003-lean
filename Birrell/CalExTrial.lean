module

public import Birrell.CalExPlace
public import Birrell.CalExSmall
public import Birrell.CalExFlag

@[expose] public section
set_option autoImplicit false
namespace Birrell.Cal.Ex
open Matrix Lat.Trine Monitor Ten
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section

set_option maxHeartbeats 900000


variable {k : ℕ} {t p g : ℝ}

/-- The monitor is fixed. It passes both the first two levels and
the exterior, and identifies a single auxiliary on level three. -/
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

theorem realize {ρ : Fin 4 → M 3 3} (h : (k:ℝ)*t^2=1) (s : Small ρ p g) :
    Witness k t p g := by
  obtain ⟨a,r,E,F,L,b,l,d,c⟩ := s
  let J := frame k t
  have j : Jᴴ * J = 1 := frame_unit h
  obtain ⟨U,V,K,f,u,n,m,v⟩ := place j a b l
  obtain ⟨proj,state,fixed⟩ := aux_ok k
  have ap : aux k * aux k = aux k := proj.isIdempotentElem
  have w : Detector (1-aux k) (fun _ : Fin 1 => aux k) (fun _ => aux k) :=
    ⟨Lat.star_pos proj.one_sub,fun _ => state.1,by simpa using
      (PosSemidef.zero : (0 : M (k+3) (k+3)).PosSemidef),fun _ => state⟩
  have eq : ∑ i, (Lat.Trine.padded J ∘ ρ) i = J * (∑ i, ρ i) * Jᴴ := by
    simp only [Lat.Trine.padded,Function.comp_apply,Matrix.mul_sum,Matrix.sum_mul]
  have cost (Y : M (k+3) (k+3)) :
      paperCost Y (Lat.Trine.padded J ∘ ρ) = paperCost (Jᴴ * Y * J) ρ := by
    rw [paperCost,eq,compression_pairing,paperCost]
  refine ⟨_,U,V,K,f,u,n,w,(home_ok k).1,(home_ok k).2,?_,?_,v.trans d,m.trans c,?_,?_,?_,?_⟩
  · rw [cost,Matrix.mul_assoc Jᴴ,Matrix.sub_mul,Matrix.one_mul,show aux k*J=0 from aux_frame k t,
      sub_zero,j,Five.full_cost a]
  · norm_num [auxError,uniform,ap,state.2]
  · rw [deltaG_eq f,cost,show Jᴴ*home k*J=pl from home_frame k t,r]
  · simp [deltaP,Matrix.sub_mul,fixed]
  · rw [gameFlag,Lat.avg,eq,Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,
      show flag k t*J=0 from flag_frame h]
    simp
  · simp [auxFlag,flag_aux]

theorem Witness.toTrial (x : Witness k t p g) (γ : ℝ) : Trial (k+3) 3 1 γ 0 0 p g 0 := by
  obtain ⟨ρ,E,F,L,f,u,n,w,d,r,m,v,a,b,c,j,_⟩ := x
  exact ⟨ρ,E,F,L,1-aux k,fun _ => aux k,fun _ => aux k,home k,
    f,u,Five.simulated_of_null n,w,d,r,m.symm,v.symm,by rw [a,b,mul_zero,sub_zero],c.symm,j.symm⟩

end
end Birrell.Cal.Ex
