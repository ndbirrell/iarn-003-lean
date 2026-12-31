module

public import Birrell.AttSixFrame
public import Birrell.AttTransport
public import Birrell.TenCompressFrame

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Att
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {d n : ℕ}

/-- Compress the span of the four prepared columns and two columns spanning
the monitored plane. Only the action of the contraction on this span matters. -/
theorem plane_contraction (A : M d 4) {P : M d d}
    (hp : IsStarProjection P) (hr : P.rank = 2) :
    ∃ T : M d 6, ‖T‖ ≤ 1 ∧ T * (Tᴴ * A) = A ∧ T * Tᴴ * P = P := by
  obtain ⟨B,_,hb⟩ := Ten.compression_frame hp hr
  let V : M d 6 := of fun i => Fin.append (A i) (B i)
  obtain ⟨T,ht,hev⟩ := span_contraction V
  rw [← Matrix.mul_assoc] at hev
  have eb : T*Tᴴ*B=B := by
    ext i j : 2
    have h := congrArg (fun W : M d 6 => W i (Fin.natAdd 4 j)) hev
    simpa only [Matrix.mul_apply,V,Matrix.of_apply,Fin.append_right] using h
  refine ⟨T,ht,?_,?_⟩
  · rw [← Matrix.mul_assoc]
    ext i j : 2
    have h := congrArg (fun W : M d 6 => W i (Fin.castAdd 2 j)) hev
    simpa only [Matrix.mul_apply,V,Matrix.of_apply,Fin.append_left] using h
  · rw [← hb,← Matrix.mul_assoc,eb]

theorem plane_preserved {T : M d n} {P : M d d} (hp : IsStarProjection P)
    (he : T*Tᴴ*P=P) :
    IsStarProjection (Tᴴ*P*T) ∧ (Tᴴ*P*T).rank = P.rank := by
  have hh : Pᴴ = P := hp.isSelfAdjoint
  have eh : P * (T*Tᴴ) = P := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,hh] using
      congrArg conjTranspose he
  have eq : T * (Tᴴ*P*T) * Tᴴ = P := by
    calc
      _ = (T*Tᴴ*P) * (T*Tᴴ) := by simp only [Matrix.mul_assoc]
      _ = P := by rw [he,eh]
  refine ⟨⟨?_,?_⟩,le_antisymm ?_ ?_⟩
  · change (Tᴴ*P*T)*(Tᴴ*P*T)=Tᴴ*P*T
    calc
      _ = Tᴴ * (P * (T*Tᴴ*P)) * T := by simp only [Matrix.mul_assoc]
      _ = Tᴴ * P * T := by rw [he,show P*P=P from hp.isIdempotentElem]
  · change (Tᴴ*P*T)ᴴ=Tᴴ*P*T
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,hh,Matrix.mul_assoc]
  · exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · calc
      _ = (T * (Tᴴ*P*T) * Tᴴ).rank := congrArg rank eq.symm
      _ ≤ _ := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

/-- The six-dimensional realisation keeps every separate leakage unchanged,
along with the binary success, match loss and omitted-label condition. -/
theorem six {A : M d 4} {P : M d d} {O : Fin 3 → M d d} {D : Fin 4 → M d d}
    {k : Count} {e : ℝ} (ha : WeightedFour A) (hp : IsStarProjection P)
    (hr : P.rank = 2) (ho : ∀ j, BinaryObservable (O j)) (hd : valid k D)
    (hc : ∀ i, 1-(P*letters A i).trace.re ≤ e) :
    PureTrial 6 .cap k e (paperCost P (letters A)) (success O (letters A))
      (matchLoss (letters A) D) := by
  obtain ⟨T,ht,he,hp'⟩ := plane_contraction A hp hr
  obtain ⟨hpT,hrT⟩ := plane_preserved hp hp'
  let X := Tᴴ*A
  have tx : T*X = A := he
  have hx : Tᴴ * (T*X) = X := by rw [tx]
  have hw : WeightedFour X := by
    apply weights_gram ha
    change (Tᴴ*A)ᴴ * X = _
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,tx]
  obtain ⟨F,G,hf,hg,hs,hl⟩ := transport ht hx ho hd
  rw [tx] at hs hl
  have eq (i) : (P*letters A i).trace = (Tᴴ*P*T*letters X i).trace := by
    rw [← tx,letters_mul,compression_pairing]
  refine ⟨X,Tᴴ*P*T,F,G,hw,hpT,hrT.trans hr,hf,hg,?_,?_,hs,hl⟩
  · intro _ i
    rw [← eq]
    exact hc i
  · simp only [paperCost,Matrix.mul_sum,trace_sum,eq]

end
end Birrell.Decode.Att
