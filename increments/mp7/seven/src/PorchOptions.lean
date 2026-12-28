import PorchReach
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Porch
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo
noncomputable section

open Cubes
open Cubes.Law
variable {s x y : ℝ} {B : Region} {t : Branch} {r : Route}

lemma near_of (ha : Law.on B (atP s x y)) (hb : boundary B=true) : Near s x y := by
  simp only [boundary,Bool.and_eq_true,decide_eq_true_eq] at hb
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := hb
  have h1' : (B.x.scale:ℝ) ≤ 2*B.x.small := by exact_mod_cast h1
  have h2' : 25*(B.x.great:ℝ) ≤ 17*B.x.scale := by exact_mod_cast h2
  have h3' : 97*(B.y.scale:ℝ) ≤ 100*B.y.small := by exact_mod_cast h3
  have h4' : 97*(B.z.scale:ℝ) ≤ 100*B.z.small := by exact_mod_cast h4
  simp only [Law.on,atP,Petal.Segment.inside] at ha
  obtain ⟨⟨e,f,g⟩,⟨i,j,_⟩,⟨u,v,_⟩⟩ := ha
  exact ⟨⟨lt_of_mul_lt_mul_left (by linarith only [h1',f]) e.le,
    le_of_mul_le_mul_left (by linarith only [h2',g]) e⟩,
    lt_of_mul_lt_mul_left (by linarith only [h3',j]) i.le,
    lt_of_mul_lt_mul_left (by linarith only [h4',v]) u.le⟩

lemma by_route (h : Range s x y) (ha : Law.on B (atP s x y)) (hc : ready B r=true) :
    Options s x y := by
  cases r with
  | a => exact .inl (optA h ha hc)
  | b => exact .inr (.inl (optB h ha hc))
  | c => exact .inr (.inr (.inl (optC h ha hc)))
  | d => exact .inr (.inr (.inr (.inl (optD h ha hc))))
  | near => exact .inr (.inr (.inr (.inr (.inl (near_of ha hc)))))
  | e =>
    simp only [ready,Bool.and_eq_true] at hc
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := hc
    exact .inr (.inr (.inr (.inr (.inr (backup h ha h1 h2 h3 (.inr h4))))))
  | f =>
    simp only [ready,Bool.and_eq_true] at hc
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := hc
    exact .inr (.inr (.inr (.inr (.inr (backup h ha h1 h2 h3 (.inl h4))))))

lemma split (P : Point) (h : Law.on B P) (d : Petal.Coord) :
    Law.on (shift B d false) P ∨ Law.on (shift B d true) P := by
  obtain ⟨h1,h2,h3⟩ := h
  cases d
  · exact (Petal.Segment.split h1).imp (fun h => ⟨h,h2,h3⟩) (fun h => ⟨h,h2,h3⟩)
  · exact (Petal.Segment.split h2).imp (fun h => ⟨h1,h,h3⟩) (fun h => ⟨h1,h,h3⟩)
  · exact (Petal.Segment.split h3).imp (fun h => ⟨h1,h2,h⟩) (fun h => ⟨h1,h2,h⟩)
  · exact (Petal.Segment.split h3).imp (fun h => ⟨h1,h2,h⟩) (fun h => ⟨h1,h2,h⟩)

lemma branch (h : Range s x y) (ha : Law.on B (atP s x y)) (hc : verify B t=true) :
    Options s x y := by
  induction t generalizing B with
  | node r => exact by_route (r:=r) h ha hc
  | fork d l r hl hr =>
    rw [verify,Bool.and_eq_true] at hc
    exact (split _ ha d).elim (fun u => hl u hc.1) (fun u => hr u hc.2)

theorem options (h : Range s x y) : Options s x y := by
  have ha : Law.on unit (atP s x y) := by
    norm_num [Law.on,unit,atP,Petal.Segment.inside]
    exact ⟨⟨h.hs.1,h.hs.2.le⟩,⟨div_pos h.hx.1 h.hy.1,(div_le_one h.hy.1).mpr h.order⟩,
      h.hy.1,h.hy.2⟩
  exact branch h ha certR

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Porch
