import Stability

/-! Second-moment alternatives. A different weight is allowed for each
group, and also for each of the two colours. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {f g h : Kernel} {p : Bias} {d : Axis} {t : Tab} {v w : ℝ}

def ms (p : Bias) (f : Kernel) := avg p (fun z => (f z)^2)
lemma ms_nn (p : Bias) (f : Kernel) : 0 ≤ ms p f := avg_nonneg (fun _ => sq_nonneg _) _
lemma ms_split (p : Bias) (f : Kernel) (d : Axis) :
    ms p f = (1-(p d:ℝ))*ms (pin p d false) f+(p d:ℝ)*ms (pin p d true) f :=
  avg_split p d _
lemma Ignores.ms_eq (hf : Ignores f d) (b : Bool) (p : Bias) :
    ms (pin p d b) f = ms p f := by
  apply pin_relabel
  intro x y he
  rw [hf x y he]

lemma sq_step {x y a b c d e f p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hx : x^2 ≤ a*b*c) (hy : y^2 ≤ d*e*f) (h1 : q+p=1)
    (hs : a=d ∨ b=e ∨ c=f) :
    (q*x+p*y)^2 ≤ (q*a+p*d)*(q*b+p*e)*(q*c+p*f) := by
  rcases hs with rfl|rfl|rfl
  · rw [← add_mul q p a,h1,one_mul]
    rw [show a*b*c=b*c*a by ring] at hx
    rw [show a*e*f=e*f*a by ring] at hy
    convert (mix hb hc he hf ha hp hq hx hy).1 using 1
    ring
  · rw [← add_mul q p b,h1,one_mul]
    rw [mul_right_comm] at hx hy
    convert (mix ha hc hd hf hb hp hq hx hy).1 using 1
    ring
  · rw [← add_mul q p c,h1,one_mul]
    exact (mix ha hb hd he hc hp hq hx hy).1

theorem triple_sq (hdep : ReadTwo f g h) (p : Bias) :
    (avg p (fun z => f z*g z*h z))^2 ≤ ms p f*ms p g*ms p h := by
  by_cases hz : live p = ∅
  · obtain ⟨z,he⟩ := pure_law hz
    simp only [ms,he,mul_pow,le_refl]
  obtain ⟨d,hd⟩ := Finset.nonempty_iff_ne_empty.mpr hz
  have h1 := triple_sq hdep (pin p d false)
  have h2 := triple_sq hdep (pin p d true)
  rw [avg_split p d,ms_split p f d,ms_split p g d,ms_split p h d]
  apply sq_step (mem_live.mp hd).1 (sub_pos.mpr (mem_live.mp hd).2)
    (ms_nn _ _) (ms_nn _ _) (ms_nn _ _) (ms_nn _ _) (ms_nn _ _) (ms_nn _ _) h1 h2
    (by ring)
  rcases hdep d with ha|ha|ha
  · exact .inl ((ha.ms_eq false p).trans (ha.ms_eq true p).symm)
  · exact .inr (.inl ((ha.ms_eq false p).trans (ha.ms_eq true p).symm))
  · exact .inr (.inr ((ha.ms_eq false p).trans (ha.ms_eq true p).symm))
termination_by (live p).card
decreasing_by all_goals exact pin_live hd _

def colSq (t : Tab) (p : Bias) (G : Team) (b : Bool) := ms p (block t p b G)
def lossSq (t : Tab) (p : Bias) (G : Team) :=
  colSq t p G true * colSq t p G false

theorem split_square (t : Tab) (p : Bias) (s : Split) (b : Bool) :
    (winMass t b p)^2 ≤ colSq t p s.first b * colSq t p s.second b * colSq t p s.third b := by
  rw [split_payoff t p b s]
  exact triple_sq (dep_groups s.fg s.fl s.gl (block_sees _ _ _ _)
    (block_sees _ _ _ _) (block_sees _ _ _ _)) p

theorem split_product (t : Tab) (p : Bias) (s : Split) :
    (headPoly p t * tailPoly p t)^2 ≤ lossSq t p s.first * lossSq t p s.second * lossSq t p s.third := by
  have ha := split_square t p s true
  have hb := split_square t p s false
  have hh := mul_le_mul ha hb (sq_nonneg _) ((sq_nonneg _).trans ha)
  change (winMass t true p * winMass t false p)^2 ≤ _
  rw [mul_pow]
  refine hh.trans_eq ?_
  unfold lossSq
  ring

structure ThreeAway where
  first : Team
  second : Team
  third : Team
  last : Team
  fg : Disjoint first second
  fl : Disjoint first third
  fr : Disjoint first last
  gl : Disjoint second third
  gr : Disjoint second last
  lr : Disjoint third last
  cover : first ∪ second ∪ third ∪ last = Finset.univ

lemma pull_four (t : Tab) (p : Bias) (b : Bool) {F G L R : Team}
    (hFG : Disjoint F G) (hFL : Disjoint F L) (hFR : Disjoint F R)
    {g l r : Kernel} (hg : Sees G g) (hl : Sees L l) (hr : Sees R r) :
    avg p (fun z => raw t b F z * g z * l z * r z) =
    avg p (fun z => block t p b F z * g z * l z * r z) := by
  rw [← patch_avg (internal F) p (fun z => raw t b F z * g z * l z * r z)]
  congr 1
  funext z
  simp only [hg.on_patch hFG,hl.on_patch hFL,hr.on_patch hFR]
  unfold block avg
  simp only [Finset.sum_mul,mul_assoc]

lemma three_away_payoff (t : Tab) (p : Bias) (s : ThreeAway) (b : Bool) :
    winMass t b p = avg p (fun z => block t p b s.first z *
      block t p b s.second z * block t p b s.third z * raw t b s.last z) := by
  have h0 : win t b = fun z => raw t b s.first z * raw t b s.second z *
      raw t b s.third z * raw t b s.last z := by
    funext z
    unfold win raw
    rw [← s.cover,Finset.prod_union (Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨s.fr,s.gr⟩,s.lr⟩),
      Finset.prod_union (Finset.disjoint_union_left.mpr ⟨s.fl,s.gl⟩),Finset.prod_union s.fg]
  unfold winMass
  rw [h0,pull_four t p b s.fg s.fl s.fr (raw_sees _ _ _) (raw_sees _ _ _) (raw_sees _ _ _)]
  have he (x y z w : Kernel) : (fun u => x u*y u*z u*w u) =
      (fun u => y u*x u*z u*w u) := by funext u;ring
  have hu (x y z w : Kernel) : (fun u => x u*y u*z u*w u) =
      (fun u => z u*x u*y u*w u) := by funext u;ring
  rw [he,pull_four t p b s.fg.symm s.gl s.gr (block_sees _ _ _ _) (raw_sees _ _ _) (raw_sees _ _ _)]
  rw [hu,pull_four t p b s.gl.symm s.fl.symm s.lr
    (block_sees _ _ _ _) (block_sees _ _ _ _) (raw_sees _ _ _)]
  congr 1
  funext z
  ring

def shield (t : Tab) (p : Bias) (G : Team) (r : ℝ) (z : Roll) :=
  max (block t p true G z / r) (block t p false G z / (1-r))

lemma shield_seen (t : Tab) (p : Bias) (G : Team) (r : ℝ) :
    Sees G (shield t p G r) := by
  intro z y h
  unfold shield
  rw [block_sees t p true G z y h,block_sees t p false G z y h]

lemma raw_sum (t : Tab) {G : Team} (h : G.Nonempty) (z : Roll) :
    raw t true G z + raw t false G z ≤ 1 := by
  obtain ⟨i,hi⟩ := h
  have he (b : Bool) : raw t b G z ≤ face b (output t i z) := by
    unfold raw
    rw [← Finset.mul_prod_erase _ (fun j => face b (output t j z)) hi]
    exact mul_le_of_le_one_right (face_range _ _).1
      (Finset.prod_le_one (fun _ _ => (face_range _ _).1) (fun _ _ => (face_range _ _).2))
  have hh := add_le_add (he true) (he false)
  simpa [face] using hh

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
