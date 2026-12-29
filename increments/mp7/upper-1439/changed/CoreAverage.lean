import CoreRandom
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section

namespace Small
variable {S T V : Finset Axis} {F G H : Roll → Rule}

def mixed (p : Bias) (F : Roll → Rule) : Entry := fun x y =>
  ⟨avg p (fun z => flag (F z x y)),
    avg_nonneg (fun _ => (flag_range _).1) _,
    (avg_mono p (fun _ => (flag_range (F _ x y)).2)).trans_eq (avg_one _)⟩

lemma mix_face (p : Bias) (F : Roll → Rule) (s x y : Bool) :
    avg p (fun z => colour s (F z x y)) = face s (mixed p F x y) := by
  cases s
  · exact avg_compl _ _
  · rfl

lemma mix_event (hF : Read S F) (hG : Read T G) (hH : Read V H) (h1 : Disjoint S T)
    (h2 : Disjoint T V) (h3 : Disjoint V S) (p : Bias) (s x y u : Bool) :
    avg p (fun z => event3 (F z) (G z) (H z) s x y u) =
    event (mixed p F) (mixed p G) (mixed p H) s x y u := by
  rw [factor3 p hF hG hH h1 h2 h3 (fun f g h => event3 f g h s x y u)]
  unfold event3 event
  simp only [avg_right,avg_left,mix_face]

lemma mix_three (hF : Read S F) (hG : Read T G) (hH : Read V H) (h1 : Disjoint S T)
    (h2 : Disjoint T V) (h3 : Disjoint V S) (p : Bias) (a b c : ℝ) (s : Bool) :
    avg p (fun z => mass3 a b c (F z) (G z) (H z) s) =
      column a b c (mixed p F) (mixed p G) (mixed p H) s := by
  unfold mass3 column law3
  simp only [avg_bern,mix_event hF hG hH h1 h2 h3 p]

end Small
namespace Triangle
variable (r : Triangle) {t : Tab}

lemma law_first (ht : Admissible t) (p : Bias) (s : Bool) :
    avg p (block t p s r.team) = Small.column (p r.d) (p r.e) (p r.f)
      (Small.mixed p (r.rowI t true)) (Small.mixed p (r.rowJ t true))
      (Small.mixed p (r.rowK t true)) s := by
  have h1 : r.i ∈ r.team := by simp [team]
  have h2 : r.j ∈ r.team := by simp [team]
  have h3 : r.k ∈ r.team := by simp [team]
  have hf : Read (extAt r.team r.i) (r.rowI t true) := r.row_readset _ _ _ _
  have hg : Read (extAt r.team r.j) (r.rowJ t true) := r.row_readset _ _ _ _
  have hh : Read (extAt r.team r.k) (r.rowK t true) := r.row_readset _ _ _ _
  have he := Small.mix_three hf hg hh (ext_disjoint h1 h2 r.ij)
    (ext_disjoint h2 h3 r.jk) (ext_disjoint h3 h1 r.ki) p (p r.d) (p r.e) (p r.f) s
  rw [←he]
  congr 1
  funext z
  exact r.evaluate ht p true s z

theorem first_cap (ht : Admissible t) (p : Bias) :
    8*(avg p (block t p true r.team)*avg p (block t p false r.team)) ≤ 6197/10000 := by
  rw [r.law_first ht,r.law_first ht]
  exact Small.random_bound _ _ _ _ _ _

end Triangle
end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
