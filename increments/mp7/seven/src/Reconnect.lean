import Positive

/-! A local network of extra switches can change the five remaining
responses after one pair has been removed. The switches need only
be monotone. Their joint success and their individual means are
the two quantities used by the comparison. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section

namespace Extra
variable {F G H : Local 7} {p q : Bias} {d : Axis} {b : Bool}

def fillLocal (i : Player) (u : SeenDie 7 i → Bool) : Roll :=
  fun a => if hi : i ∈ a.val then u ⟨a,hi⟩ else false

def orient (b : Bool) (v : I) : I := if b then v else flip v

lemma orient_face (b : Bool) (v : I) : face b (orient b v) = v := by
  cases b <;> simp [face,orient,Optimality.flip]
lemma orient_other (b : Bool) (v : I) : face (!b) (orient b v) = 1-(v:ℝ) := by
  cases b <;> simp [face,orient,Optimality.flip]

def network (hF : Valid F) (hG : Valid G) (b : Bool) : Family := fun z i u =>
  orient b ⟨F i (fillLocal i u) * G i z,
    mul_nonneg (hF.bound i _).1 (hG.bound i _).1,
    mul_le_one₀ (hF.bound i _).2 (hG.bound i _).1 (hG.bound i _).2⟩

lemma network_private (hF : Valid F) (hG : Valid G) (b : Bool) :
    Private (network hF hG b) := by
  intro d x y he i hi
  have h : G i x = G i y := hG.seen i x y (fun a ha => he a (fun h => hi (h ▸ ha)))
  funext u
  unfold network
  congr 1
  apply Subtype.ext
  exact congrArg (fun v => F i (fillLocal i u)*v) h

lemma fill_agrees (hF : Valid F) (i : Player) (z : Roll) :
    F i (fillLocal i (fun j => z j.val)) = F i z :=
  hF.seen i _ _ (fun a ha => by simp [fillLocal,ha])

lemma on_response (hF : Valid F) (hG : Valid G) (b : Bool) (i : Player) (z x : Roll) :
    person (network hF hG b z) b i x = F i x * G i z := by
  unfold person output network
  rw [orient_face]
  simp only [fill_agrees hF]

lemma off_response (hF : Valid F) (hG : Valid G) (b : Bool) (i : Player) (z x : Roll) :
    person (network hF hG b z) (!b) i x = 1-F i x * G i z := by
  unfold person output network
  rw [orient_other]
  simp only [fill_agrees hF]

theorem network_on (hF : Valid F) (hG : Valid G) (b : Bool) (p q : Bias) (d : Axis) :
    residual (network hF hG b) d p q b = joint p d.valᶜ F * joint q d.valᶜ G := by
  have he (z x : Roll) : raw (network hF hG b z) b d.valᶜ x =
      (∏ i ∈ d.valᶜ, F i x)*(∏ i ∈ d.valᶜ, G i z) := by
    unfold raw
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => on_response hF hG b i z x
  unfold residual joint
  have hu (z : Roll) := funext (he z)
  simp only [hu,avg_right,avg_left]

lemma network_off_row (hF : Valid F) (hG : Valid G) (b : Bool) (q : Bias) (S : Team)
    (hg : ∀ i ∈ S, Monotone (G i)) (x : Roll) :
    (∏ i ∈ S, (1-F i x*marginal q G i)) ≤
      avg q (fun z => raw (network hF hG b z) (!b) S x) := by
  let R : Local 7 := fun i z => person (network hF hG b z) (!b) i x
  have hh (i : Player) (hi : i ∈ S) : Antitone (R i) := by
    intro y z he
    unfold R
    rw [off_response,off_response]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (hg i hi he) (hF.bound i x).1) _
  have ha (i) : avg q (R i) = 1-F i x*marginal q G i := by
    simp only [R,off_response,avg_compl,avg_left,marginal]
  have he := positive_group q S R hh (fun _ _ _ => (face_range _ _).1)
  simp only [ha] at he
  exact he

theorem network_off (hF : Valid F) (hG : Valid G) (hH : Valid H)
    (b : Bool) (p q : Bias) (d : Axis)
    (hg : ∀ i ∈ d.valᶜ, Monotone (G i))
    (hu : ∀ i ∈ d.valᶜ, ∀ x, F i x * marginal q G i ≤ H i x) :
    joint p d.valᶜ (opposite H) ≤ residual (network hF hG b) d p q (!b) := by
  unfold residual
  have he (f : Roll → Roll → ℝ) :
      avg q (fun z => avg p (f z)) = avg p (fun x => avg q (fun z => f z x)) := by
    unfold avg
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => mul_left_comm _ _ _
  rw [he (fun z x => raw (network hF hG b z) (!b) d.valᶜ x)]
  apply avg_mono
  intro x
  exact le_trans (Finset.prod_le_prod
    (fun i _ => (valid_opposite hH |>.bound i x).1)
    (fun i hi => sub_le_sub_left (hu i hi x) _))
      (network_off_row hF hG b q d.valᶜ hg x)

theorem network_cost (hF : Valid F) (hG : Valid G) (hH : Valid H)
    (p q : Bias) (d : Axis)
    (hg : ∀ i ∈ d.valᶜ, Monotone (G i))
    (hu : ∀ i ∈ d.valᶜ, ∀ x, F i x*marginal q G i ≤ H i x) :
    (joint p d.valᶜ (opposite H)-value 7) * (joint p d.valᶜ F * joint q d.valᶜ G) ≤
      value 7 * joint p d.valᶜ (opposite H) := by
  have hx := network_on hF hG true p q d
  exact joint_restriction (network_private hF hG true)
    ⟨mul_nonneg (joint_nn hF _ _) (joint_nn hG _ _),hx.ge⟩
    ⟨joint_nn (valid_opposite hH) _ _,network_off hF hG hH true p q d hg hu⟩

end Extra
end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
