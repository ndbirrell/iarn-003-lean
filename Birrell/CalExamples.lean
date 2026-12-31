module

public import Birrell.CalExTrial

@[expose] public section
set_option autoImplicit false
namespace Birrell.Cal
open Ex
open Matrix Lat.Trine Monitor Ten
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section

set_option maxHeartbeats 900000


/-- Both protocols have the same physical detector and projector.
Only the orthogonal fourth letter populates the additional level. -/
theorem fixed_games :
    Witness 1 1 (1/2 + Real.sqrt 5/8) 0 ∧ Witness 1 1 (7/8) (1/4) := by
  obtain ⟨ρ,h⟩ := ordinary
  have q : (Real.sqrt (1/2))^2=1/2 := Real.sq_sqrt (by norm_num)
  exact ⟨realize (by norm_num) h,realize (by norm_num) (leaking q)⟩

theorem hidden_games (γ : ℝ) :
    Trial 4 3 1 γ 0 0 (1/2 + Real.sqrt 5/8) 0 0 ∧
    Trial 4 3 1 γ 0 0 (7/8) (1/4) 0 :=
  ⟨fixed_games.1.toTrial γ,fixed_games.2.toTrial γ⟩

/-- With the letter indexed zero in the trine construction, the
fourth state of the manuscript is exactly the equal superposition
projector on the exterior. -/
theorem exterior_letter {k : ℕ} {t : ℝ} (a : ℝ) (h : (k:ℝ)*t^2 = 1) :
    Lat.Trine.padded (frame k t) (leak a 0) = vecMulVec (w k t) (star (w k t)) ∧
      Density (vecMulVec (w k t) (star (w k t))) := by
  have x : Lat.Trine.padded (frame k t) edge = vecMulVec (w k t) (star (w k t)) := by
    rw [Lat.Trine.padded,edge,letter,outer,mul_vecMulVec,vecMulVec_mul]
    ext i j
    simp [Lat.Trine.ket,phase,vecMulVec_apply,vecMul,dotProduct,
      Fin.sum_univ_three,frame]
  refine ⟨x,?_,?_⟩
  · exact posSemidef_vecMulVec_self_star _
  · rw [← x,Lat.Trine.padded,trace_mul_comm,← Matrix.mul_assoc,frame_unit h,Matrix.one_mul]
    exact (letter_density (a:=0) (b:=0) (c:=1) (by norm_num) 0).2

/-- The coherent example. All five exterior basis checks pass
individually, but the trine strategy with the fourth letter on the
missed direction is invisible to this very same audit. -/
theorem coherent_game :
    let t := Real.sqrt (1/5)
    let Z := flag 5 t
    IsStarProjection Z ∧ Z.rank = 4 ∧ BinaryEffects Z (1-Z) ∧
    Z = 1 - home 5 - vecMulVec (w 5 t) (star (w 5 t)) ∧
    (∀ i : Fin 8, 3 ≤ i.val → (Z i i).re = 0.8) ∧ Z *ᵥ w 5 t = 0 ∧
    ¬ Certified 3 0.8 Z ∧ Witness 5 t (7/8) (1/4) := by
  intro t Z
  have e : t^2=1/5 := Real.sq_sqrt (by norm_num)
  have h : ((5:ℕ):ℝ)*t^2=1 := by rw [e]; norm_num
  obtain ⟨p,q⟩ := clear_ok h
  have f : IsStarProjection Z := p.one_sub
  have z : Z.rank = 4 := by
    have r := projection_rank_trace f
    rw [show Z = 1 - clear 5 t from rfl,trace_sub,trace_one,q] at r
    norm_num at r
    exact_mod_cast r.symm
  exact ⟨f,z,⟨Lat.star_pos f,Lat.star_pos f.one_sub,by abel⟩,flag_eq 5 t,
    fun i j => by rw [show Z=flag 5 t from rfl,flag_basis i j,e]; norm_num,
    flag_w h,not_certified h (by norm_num),realize h (leaking (a:=Real.sqrt (1/2))
      (Real.sq_sqrt (by norm_num)))⟩

end
end Birrell.Cal
