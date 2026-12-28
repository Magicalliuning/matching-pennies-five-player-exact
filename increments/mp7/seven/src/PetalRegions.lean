import PetalBridge
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Petal
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section

open Pack
open Pack.Poly
variable {B : Box} {s h x z : ℝ} {b : Band} {d : Cert} {t : Tree}

lemma unwrap (hB : B.has s h x z) (hM : Tensor.test format (data B b d)=true) :
    0 ≤ result b d s h x z := by
  obtain ⟨e,he,he',h1⟩ := Segment.point hB.1
  obtain ⟨f,hf,hf',h2⟩ := Segment.point hB.2.1
  obtain ⟨p,hp,hp',h3⟩ := Segment.point hB.2.2.1
  obtain ⟨q,hq,hq',h4⟩ := Segment.point hB.2.2.2
  have he0 : eval e f (B.r.num X) = eval e f (B.r.den X)*h := by
    simpa only [Segment.num,Segment.den,eval,Poly.plus,Poly.times,Poly.lit,Nat.cast_one] using h1
  have hf0 : eval e f (B.s.num Y) = eval e f (B.s.den Y)*s := by
    simpa only [Segment.num,Segment.den,eval,Poly.plus,Poly.times,Poly.lit,Nat.cast_one] using h2
  have hp0 : eval p q (B.x.num X) = eval p q (B.x.den X)*x := by
    simpa only [Segment.num,Segment.den,eval,Poly.plus,Poly.times,Poly.lit,Nat.cast_one] using h3
  have hq0 : eval p q (B.z.den Y-B.z.num Y)=eval p q (B.z.den Y)*z := by
    simp only [Segment.num,Segment.den,eval,Poly.minus,Nat.cast_one]
    linarith only [h4]
  have hg := Tensor.nonneg hM he hf hp hq
  rw [data,bridge b d _ _ _ _ _ _ _ _ h s x z e f p q he0 hf0 hp0 hq0] at hg
  have hh : 0 < scale (eval e f (B.r.den X)) (eval e f (B.s.den Y)) (eval p q (B.x.den X))
      (eval p q (B.z.den Y)) := by
    simp only [scale,Segment.den,eval,Nat.cast_one]
    have ht := precision_pos
    positivity
  exact nonneg_of_mul_nonneg_right hg hh

theorem in_tree (hB : B.has s h x z) (ht : verify b B t=true) :
    ∃ d : Cert, d.valid=true ∧ 0 ≤ result b d s h x z := by
  induction t generalizing B with
  | witness d =>
    rw [verify,Bool.and_eq_true] at ht
    exact ⟨d,ht.1,unwrap hB ht.2⟩
  | fork c l r hl hr =>
    rw [verify,Bool.and_eq_true] at ht
    rcases Box.cases hB c with h0|h0
    · exact hl h0 ht.1
    · exact hr h0 ht.2

theorem root_band {m : ℝ} (hm : m ∈ Set.Icc (0:ℝ) 1) :
    ∃ (b : Band) (t : Tree), m ∈ Set.Icc b.a b.d ∧
      b.c ∈ Set.Icc (0:ℝ) (1/2) ∧ verify b root t=true := by
  rcases le_or_gt m (3/5) with h1|h1
  · refine ⟨band1,cert1,?_,?_,checked1⟩
    · norm_num [band1,Band.a,Band.d,precision,grid]
      exact ⟨hm.1,h1⟩
    · norm_num [band1,Band.c,precision,grid]
  rcases le_or_gt m (33/50) with h2|h2
  · refine ⟨band2,cert2,?_,?_,checked2⟩
    · norm_num [band2,Band.a,Band.d,precision,grid]
      exact ⟨h1.le,h2⟩
    · norm_num [band2,Band.c,precision,grid]
  rcases le_or_gt m (18/25) with h3|h3
  · refine ⟨band3,cert3,?_,?_,checked3⟩
    · norm_num [band3,Band.a,Band.d,precision,grid]
      exact ⟨h2.le,h3⟩
    · norm_num [band3,Band.c,precision,grid]
  refine ⟨band4,cert4,?_,?_,checked4⟩
  · norm_num [band4,Band.a,Band.d,precision,grid]
    exact ⟨h3.le,hm.2⟩
  · norm_num [band4,Band.c,precision,grid]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Petal
