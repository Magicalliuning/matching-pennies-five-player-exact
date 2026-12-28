import OfferWeight
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.PricePair
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo
noncomputable section
variable {p : Bias} {t : Tab} {r : Triangle} {s : Bool} {F G : Kernel}
  {u v a b c A B D q f g K M C z : ℝ}

open Cubes Cubes.Law
def mark (R : Region) (v a b c C : Law) : Bool :=
  Law.test 150 R (C-v*(a*(1-left))) &&
  Law.test 150 R ((1+left)*C^2-(1-left)*(v*(a+(2*b-a)*left))^2) &&
  Law.test 150 R (C-v*(a-2*(a-b)*left+(a-2*b+c)*left^2))

def entry (R : Region) (A B a b c C : ℕ) : Bool :=
  mark R (num A+num B*left^2) (num a) (num b) (num c) (num C) &&
  mark R ((num A+num B)*left) (num a) (num b) (num c) (num C)

def list (R : Region) (_ : Unit) :=
  entry R 100 231 4 2 1 400 && entry R 0 1 6 3 2 2 && entry R 0 50 7 3 2 101

def split : ℕ → Channel.Grid Unit
  | 0 => .leaf ()
  | j+1 => .split .prob (split j) (split j)

set_option maxHeartbeats 2500000 in
theorem cert : Channel.runGrid list Porch.unit (split 5) = true := by decide +kernel

def At (u : ℝ) := Point.mk u 1 1
variable {R : Region} {f' g' i' j' k' : Law}
lemma valid (h : Law.on R (At u)) (hh : mark R f' g' i' j' k' =true) :
    Good (eval (At u) f') (eval (At u) g') (eval (At u) i') (eval (At u) j') (eval (At u) k') u := by
  simp only [mark,Bool.and_eq_true] at hh
  obtain ⟨⟨h1,h2⟩,h3⟩ := hh
  have ha := Law.nonneg h h1
  have hb := Law.nonneg h h2
  have hc := Law.nonneg h h3
  simp only [Law.minus,Law.power,eval,At,Nat.cast_one,Nat.cast_ofNat] at ha hb hc
  exact ⟨sub_nonneg.mp ha,sub_nonneg.mp hb,sub_nonneg.mp hc⟩

lemma pass {l m d e f k : ℕ} (h : Law.on R (At u))
    (hh : entry R l m d e f k=true) (h1 : (e:ℝ)≤d) (h2 : (f:ℝ)≤e) (h3 : 0<(k:ℝ)) :
    Validity l m d e f k u := by
  rw [entry,Bool.and_eq_true] at hh
  have ha := valid h hh.1
  have hb := valid h hh.2
  simp only [Law.power,eval,At] at ha hb
  exact ⟨Nat.cast_nonneg _,Nat.cast_nonneg _,h1,h2,Nat.cast_nonneg _,h3,ha,hb⟩

theorem menus (hu : u∈Set.Icc (0:ℝ) 1) :
    Validity 100 231 4 2 1 400 u ∧ Validity 0 1 6 3 2 2 u ∧ Validity 0 50 7 3 2 101 u := by
  rcases hu.1.eq_or_lt with h|h
  · rw [←h]
    refine ⟨?_,?_,?_⟩ <;>
      refine ⟨?_,?_,?_,?_,?_,?_,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;> norm_num [middle,total]
  have he : Law.on Porch.unit (At u) := by
    norm_num [Law.on,Porch.unit,At,Petal.Segment.inside];exact ⟨h,hu.2⟩
  obtain ⟨R,_,ha,hb⟩ := Channel.cover he cert
  simp only [list,Bool.and_eq_true] at hb
  refine ⟨?_,?_,?_⟩
  · simpa using pass ha hb.1.1 (by norm_num) (by norm_num) (by norm_num)
  · simpa using pass ha hb.1.2 (by norm_num) (by norm_num) (by norm_num)
  simpa using pass ha hb.2 (by norm_num) (by norm_num) (by norm_num)


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.PricePair
