import SoloEnvelope
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Solo
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section

variable {p : Bias} {t : Tab} {S : Team} {F G : Kernel} {b : Bool} {K L : ℝ}

def paidRow (t : Tab) (p : Bias) (b : Bool) (S : Team) : Local 7 :=
  fun i z => if i ∈ S then screen t p b S i z else 1

lemma paid_valid (t : Tab) (p : Bias) (b : Bool) (S : Team) :
    Valid (paidRow t p b S) := by
  have h := screen_valid t p b S
  constructor
  · intro i z
    dsimp only [paidRow]
    split
    · exact h.bound i z
    exact ⟨zero_le_one,le_rfl⟩
  · intro i z y he
    unfold paidRow
    rw [h.seen i _ _ he]

lemma raw_avg (t : Tab) (p : Bias) (b : Bool) (S : Team) (z : Roll) :
    avg p (fun y => raw t b S (patch (internal S) y z))=∏ i, paidRow t p b S i z := by
  unfold paidRow
  rw [←Finset.prod_filter,show Finset.univ.filter (fun i => i∈S)=S by ext; simp]
  exact subset_indep p S S (Finset.Subset.refl _)
    (fun i y => person t b i (patch (internal S) y z))
    (fun _ _ _ _ he => by dsimp only [person];rw [output_ext he])

lemma paid_square (t : Tab) (p : Bias) (b : Bool) (S : Team) :
    maxSq p (paidRow t p b S)=∏ i ∈ S, avg p (person t b i) := by
  have he (i : Player) : avg p (paidRow t p b S i) =
      if i ∈ S then avg p (person t b i) else 1 := by
    unfold paidRow
    by_cases hi : i∈S
    · simp only [if_pos hi,screen]
      rw [avg_comm p]
      exact patch_avg (internal S) _ (person t b i)
    simp [hi,avg_one]
  unfold maxSq
  simp only [he]
  rw [←Finset.prod_filter]
  simp

lemma Envelope.outer (h : Envelope p F K) (hK : 0 ≤ K) (hu : Uses (internal S)ᶜ F)
    (t : Tab) (b : Bool) :
    Soft.pay t p b S F ^ 2 ≤ (∏ i ∈ S, avg p (person t b i))*K := by
  let f := fun z => avg p (fun y => F y * raw t b S (patch (internal S) y z))
  have he (z : Roll) : f z ^ 2 ≤ (∏ i, paidRow t p b S i z)*K := by
    rw [←raw_avg]
    exact h (fun y => raw t b S (patch (internal S) y z))
      (fun y => ⟨raw_nn _ _ _ _,Finset.prod_le_one (fun _ _ => (face_range _ _).1)
        (fun _ _ => (face_range _ _).2)⟩)
  have hf : avg p f=Soft.pay t p b S F := by
    unfold Soft.pay f
    rw [←patch_avg (internal S) p (fun z => F z*raw t b S z),avg_comm p
      (fun z y => F (patch (internal S) z y)*raw t b S (patch (internal S) z y))]
    have hh (z y : Roll) : F (patch (internal S) z y)=F z :=
      hu _ _ (fun d hd => by simp [patch,Finset.mem_compl.mp hd])
    simp only [hh]
  have hh := envelope (paid_valid t p b S) f hK he p
  rwa [hf,paid_square] at hh

theorem two_sides (hF : Envelope p F K) (hK : 0 ≤ K) (hu : Uses (internal S)ᶜ F)
    (hG : Envelope p G L) (hL : 0 ≤ L) (hv : Uses (internal S)ᶜ G)
    (hc : S.card=4) (t : Tab) (b : Bool) :
    (16*Soft.pay t p b S F*Soft.pay t p (!b) S G)^2 ≤ K * L := by
  have h1 := hF.outer hK hu t b
  have h2 := hG.outer hL hv t (!b)
  have hu' := mul_le_mul h1 h2 (sq_nonneg _) ((sq_nonneg _).trans h1)
  have hp : (∏ i ∈ S, avg p (person t b i)) * (∏ i ∈ S, avg p (person t (!b) i)) ≤
      (1/4:ℝ)^4 := by
    rw [←Finset.prod_mul_distrib]
    apply le_trans _ (show (∏ _i ∈ S, (1/4:ℝ)) ≤ (1/4:ℝ)^4 by
      rw [Finset.prod_const,hc])
    apply Finset.prod_le_prod
    · exact fun _ _ => mul_nonneg (avg_nonneg (fun _ => (face_range _ _).1) _)
        (avg_nonneg (fun _ => (face_range _ _).1) _)
    intro i _
    have he : avg p (person t (!b) i)=1-avg p (person t b i) := by
      rw [←avg_compl]
      exact congrArg (avg p) (funext fun z => person_flip t i b z)
    rw [he]
    linarith only [sq_nonneg (2*avg p (person t b i)-1)]
  linarith only [hu',mul_le_mul_of_nonneg_right hp (mul_nonneg hK hL)]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Solo
