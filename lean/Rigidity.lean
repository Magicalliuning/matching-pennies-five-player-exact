import PureFinite

/-! An elementary equality analysis for two-sided Finner on the finite cube. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.BinaryReduction.Rigidity

open MeasureTheory
variable {n : ℕ}
noncomputable section

def prob (x : I) (b : Bool) : ℝ := if b then (x : ℝ) else 1 - (x : ℝ)

def pin (p : Die n → I) (d : Die n) (b : Bool) : Die n → I :=
  Function.update p d (if b then 1 else 0)

def live (p : Die n → I) : Finset (Die n) :=
  Finset.univ.filter fun d => 0 < (p d : ℝ) ∧ (p d : ℝ) < 1

@[simp] lemma mem_live {p : Die n → I} {d : Die n} :
    d ∈ live p ↔ 0 < (p d : ℝ) ∧ (p d : ℝ) < 1 := by simp [live]

lemma prob_nonneg (x : I) (b : Bool) : 0 ≤ prob x b := by
  cases b
  · exact sub_nonneg.mpr x.property.2
  · exact x.property.1

lemma mass_at (p : Die n → I) (z : Outcome n) :
    mass p z = ∏ d, prob (p d) (z d) := rfl

lemma support {p : Die n → I} {z : Outcome n} :
    0 < mass p z ↔ ∀ d, 0 < prob (p d) (z d) := by
  rw [mass_at]
  constructor
  · intro h d
    refine lt_of_le_of_ne (prob_nonneg _ _) ?_
    intro he
    exact h.ne' (Finset.prod_eq_zero (Finset.mem_univ d) he.symm)
  · exact fun h => Finset.prod_pos (fun d _ => h d)

lemma mass_good (p : Die n → I) (z : Outcome n) : 0 ≤ mass p z :=
  Finset.prod_nonneg fun _ _ => prob_nonneg _ _

lemma pin_live {p : Die n → I} {d : Die n} (hd : d ∈ live p) (b : Bool) :
    (live (pin p d b)).card < (live p).card := by
  apply Finset.card_lt_card
  constructor
  · intro e he
    by_cases h : e = d
    · subst e; cases b <;> simp [pin] at he
    · simpa only [mem_live,pin,Function.update_of_ne h] using he
  · intro h
    have hh := h hd
    cases b <;> simp [pin] at hh

lemma difference {p : Die n → I} {x y : Outcome n}
    (hx : 0 < mass p x) (hy : 0 < mass p y) {d : Die n} (h : x d ≠ y d) :
    d ∈ live p := by
  have h1 := support.mp hx d
  have h2 := support.mp hy d
  rw [mem_live]
  cases a : x d <;> cases b : y d <;> simp [a,b,prob] at h h1 h2 ⊢ <;> constructor <;> assumption

lemma pin_mass {p : Die n → I} {x : Outcome n} (hx : 0 < mass p x) (d : Die n) :
    0 < mass (pin p d (x d)) x := by
  apply support.mpr
  intro e
  by_cases h : e = d
  · subst e; cases a : x d <;> simp [pin,prob]
  · simpa only [pin,Function.update_of_ne h] using support.mp hx e

lemma splice_mass {p : Die n → I} {x y : Outcome n}
    (hx : 0 < mass p x) (hy : 0 < mass p y) (d : Die n) :
    0 < mass p (Function.update x d (y d)) := by
  apply support.mpr
  intro e
  by_cases h : e = d
  · subst e; simpa using support.mp hy d
  · simpa only [Function.update_of_ne h] using support.mp hx e

def avg (p : Die n → I) (g : Outcome n → ℝ) : ℝ :=
  ∑ z, mass p z * g z

lemma avg_nonneg {g : Outcome n → ℝ} (hg : ∀ z, 0 ≤ g z) (p : Die n → I) :
    0 ≤ avg p g := Finset.sum_nonneg fun z _ => mul_nonneg (mass_good p z) (hg z)

lemma avg_one (p : Die n → I) : avg p (fun _ => 1) = 1 := by
  have : IsProbabilityMeasure (diceLaw n) := by unfold diceLaw; infer_instance
  unfold avg
  rw [← finite_integral p (fun _ => 1),integral_const,probReal_univ,one_smul]

lemma avg_pos {g : Outcome n → ℝ} {p : Die n → I} (h : 0 < avg p g) :
    ∃ z, 0 < mass p z ∧ 0 < g z := by
  by_contra! hn
  apply (not_le.mpr h)
  apply Finset.sum_nonpos
  intro z _
  rcases (mass_good p z).eq_or_lt with hz|hz
  · rw [← hz,zero_mul]
  · exact mul_nonpos_of_nonneg_of_nonpos hz.le (hn z hz)

lemma avg_atom {g : Outcome n → ℝ} {p : Die n → I}
    (hg : ∀ z, 0 ≤ g z) {z : Outcome n} (hz : 0 < mass p z) (h : 0 < g z) :
    0 < avg p g := by
  exact lt_of_lt_of_le (mul_pos hz h) (Finset.single_le_sum
    (f := fun y => mass p y * g y)
    (fun y _ => mul_nonneg (mass_good p y) (hg y)) (Finset.mem_univ z))

lemma avg_split (p : Die n → I) (d : Die n) (g : Outcome n → ℝ) :
    avg p g = (1-(p d : ℝ))*avg (pin p d false) g + (p d : ℝ)*avg (pin p d true) g := by
  unfold avg
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  let R := ∏ e ∈ Finset.univ.erase d, prob (p e) (z e)
  have fac (q : Die n → I) (hq : ∀ e, e ≠ d → q e = p e) :
      mass q z = prob (q d) (z d) * R := by
    rw [mass_at,← Finset.mul_prod_erase _ _ (Finset.mem_univ d)]
    congr 1
    exact Finset.prod_congr rfl fun e he => by rw [hq e (Finset.mem_erase.mp he).1]
  rw [fac p (fun _ _ => rfl),fac (pin p d false) (by intro e he; simp [pin,he]),
    fac (pin p d true) (by intro e he; simp [pin,he])]
  cases h : z d <;> simp [pin,prob] <;> ring

abbrev Local (n : ℕ) := Fin n → Outcome n → ℝ

structure Valid (f : Local n) : Prop where
  bound : ∀ i z, f i z ∈ Set.Icc (0:ℝ) 1
  seen : ∀ i z u, (∀ d : Die n, i ∈ d.val → z d = u d) → f i z = f i u

def allProb (p : Die n → I) (f : Local n) := avg p (fun z => ∏ i, f i z)

def maxSq (p : Die n → I) (f : Local n) := ∏ i, avg p (f i)

lemma all_nonneg {f : Local n} (hf : Valid f) (p : Die n → I) :
    0 ≤ allProb p f := avg_nonneg (fun _ => Finset.prod_nonneg fun i _ => (hf.bound i _).1) p

lemma unchanged {f : Local n} (hf : Valid f) (p : Die n → I) {i : Fin n}
    {d : Die n} (hd : i ∉ d.val) (b : Bool) :
    avg (pin p d b) (f i) = avg p (f i) := by
  unfold avg
  rw [← finite_integral _ (f i), ← finite_integral _ (f i)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun u => hf.seen i _ _ ?_
  intro e he
  have hne : e ≠ d := by rintro rfl; exact hd he
  simp only [bits,pin,Function.update_of_ne hne]

lemma pure_law {p : Die n → I} (he : live p = ∅) :
    ∃ z, ∀ g : Outcome n → ℝ, avg p g = g z := by
  obtain ⟨z,hz,_⟩ := avg_pos (show 0 < avg p (fun _ => 1) by rw [avg_one]; norm_num)
  refine ⟨z,fun g => ?_⟩
  calc
    avg p g = avg p (fun _ => 1) * g z := by
      unfold avg
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      by_cases hu : 0 < mass p u
      · have eu : u = z := by
          funext d
          by_contra hn
          exact Finset.notMem_empty _ (he ▸ difference hu hz hn)
        simp [eu]
      · rw [le_antisymm (not_lt.mp hu) (mass_good p u)]
        ring
    _ = g z := by rw [avg_one,one_mul]
/-! A single affine slice preserves every equality. -/
def ExactMix (a b x c d y r : ℝ) : Prop :=
  x^2 = a*b*r ∧ y^2 = c*d*r ∧ (a*d+b*c)*r = 2*x*y

lemma mix {a b x c d y r p q : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hr : 0 ≤ r) (hp : 0 < p) (hq : 0 < q)
    (hx : x^2 ≤ a*b*r) (hy : y^2 ≤ c*d*r) :
    (q*x+p*y)^2 ≤ (q*a+p*c)*(q*b+p*d)*r ∧
    ((q*x+p*y)^2 = (q*a+p*c)*(q*b+p*d)*r → ExactMix a b x c d y r) := by
  have hm : 2*x*y ≤ (a*d+b*c)*r := by
    have hu := mul_le_mul hx hy (sq_nonneg _) (mul_nonneg (mul_nonneg ha hb) hr)
    have hv : (2*x*y)^2 ≤ ((a*d+b*c)*r)^2 := by
      nlinarith only [hu,sq_nonneg ((a*d-b*c)*r)]
    exact le_of_sq_le_sq hv (by positivity)
  let X := a*b*r-x^2
  let Y := c*d*r-y^2
  let Z := (a*d+b*c)*r-2*x*y
  have hX : 0 ≤ X := sub_nonneg.mpr hx
  have hY : 0 ≤ Y := sub_nonneg.mpr hy
  have hZ : 0 ≤ Z := sub_nonneg.mpr hm
  have e : (q*a+p*c)*(q*b+p*d)*r-(q*x+p*y)^2 = q^2*X+p^2*Y+p*q*Z := by
    unfold X Y Z
    ring
  constructor
  · rw [← sub_nonneg,e]
    positivity
  · intro hh
    rw [hh,sub_self] at e
    have pX : 0 ≤ q^2*X := by positivity
    have pY : 0 ≤ p^2*Y := by positivity
    have pZ : 0 ≤ p*q*Z := by positivity
    have A : q^2*X = 0 := by linarith only [e,pX,pY,pZ]
    have B : p^2*Y = 0 := by linarith only [e,pX,pY,pZ]
    have C : p*q*Z = 0 := by linarith only [e,A,B]
    exact ⟨(sub_eq_zero.mp ((mul_eq_zero.mp A).resolve_left (by positivity))).symm,
      (sub_eq_zero.mp ((mul_eq_zero.mp B).resolve_left (by positivity))).symm,
      sub_eq_zero.mp ((mul_eq_zero.mp C).resolve_left (by positivity))⟩

lemma vanishing {a b x c d y r : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : ExactMix a b x c d y r) (hx : x=0) (hy : 0 < y) :
    a = 0 ∧ b = 0 := by
  have hcd : 0 < c*d*r := by rw [← he.2.1]; positivity
  have hc0 : c ≠ 0 := by intro h; rw [h,zero_mul,zero_mul] at hcd; exact lt_irrefl _ hcd
  have hd0 : d ≠ 0 := by intro h; rw [h,mul_zero,zero_mul] at hcd; exact lt_irrefl _ hcd
  have hr0 : r ≠ 0 := by intro h; rw [h,mul_zero] at hcd; exact lt_irrefl _ hcd
  have e := he.2.2
  rw [hx,mul_zero,zero_mul] at e
  have e' := (mul_eq_zero.mp e).resolve_right hr0
  have ad : a*d = 0 := by linarith only [e', mul_nonneg ha hd, mul_nonneg hb hc]
  have bc : b*c = 0 := by linarith only [e',ad]
  exact ⟨(mul_eq_zero.mp ad).resolve_right hd0,(mul_eq_zero.mp bc).resolve_right hc0⟩

def Tight (p : Die n → I) (f : Local n) := (allProb p f)^2 = maxSq p f

def Upper (p : Die n → I) (f : Local n) := (allProb p f)^2 ≤ maxSq p f

lemma one_die {f : Local n} (hf : Valid f) {p : Die n → I} {e : Die n}
    (he : e ∈ live p) (h : ∀ s, Upper (pin p e s) f) :
    Upper p f ∧ (Tight p f → ∀ s, Tight (pin p e s) f ∧
      (0 < allProb p f → allProb (pin p e s) f = 0 →
        ∀ i ∈ e.val, avg (pin p e s) (f i) = 0)) := by
  obtain ⟨i,j,hij,heq⟩ := Finset.card_eq_two.mp e.property
  let S := (Finset.univ.erase i).erase j
  let R := ∏ k ∈ S, avg p (f k)
  have hn (k : Fin n) (q : Die n → I) : 0 ≤ avg q (f k) :=
    avg_nonneg (fun z => (hf.bound k z).1) q
  have hr : 0 ≤ R := Finset.prod_nonneg fun k _ => hn _ _
  have separate (q : Die n → I) (hR : ∀ k ∈ S, avg q (f k) = avg p (f k)) :
      maxSq q f = avg q (f i)*avg q (f j)*R := by
    have hj : j ∈ Finset.univ.erase i := by simp [hij.symm]
    have hrest : R = ∏ k ∈ S, avg q (f k) :=
      Finset.prod_congr rfl fun k hk => (hR k hk).symm
    rw [hrest,mul_assoc]
    unfold S maxSq
    rw [Finset.mul_prod_erase _ (fun k => avg q (f k)) hj,Finset.mul_prod_erase _ (fun k => avg q (f k)) (Finset.mem_univ _)]
  have sep (b : Bool) :
      maxSq (pin p e b) f = avg (pin p e b) (f i)*avg (pin p e b) (f j)*R := by
    apply separate
    intro k hk
    apply unchanged hf
    rw [heq]
    simp only [S,Finset.mem_erase,Finset.mem_univ,and_true] at hk
    simp [hk.1,hk.2]
  have h' (s : Bool) := h s
  unfold Upper at h'
  simp only [sep] at h'
  have hh := mix (hn i (pin p e false)) (hn j (pin p e false))
    (hn i (pin p e true)) (hn j (pin p e true)) hr
    (mem_live.mp he).1 (sub_pos.mpr (mem_live.mp he).2) (h' false) (h' true)
  have mean : allProb p f =
      (1-(p e : ℝ))*allProb (pin p e false) f+(p e : ℝ)*allProb (pin p e true) f :=
    avg_split p e _
  constructor
  · unfold Upper
    rw [mean,separate p (fun _ _ => rfl),avg_split p e (f i),avg_split p e (f j)]
    exact hh.1
  · intro ht s
    unfold Tight at ht
    rw [mean,separate p (fun _ _ => rfl),avg_split p e (f i),avg_split p e (f j)] at ht
    have he' := hh.2 ht
    constructor
    · unfold Tight
      rw [sep]
      cases s
      · exact he'.1
      · exact he'.2.1
    · intro hp hz k hk
      rw [heq] at hk
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk
      rw [mean] at hp
      cases s
      · have hy : 0 < allProb (pin p e true) f := by
          rw [hz,mul_zero,zero_add] at hp
          exact pos_of_mul_pos_right hp (p e).property.1
        have both := vanishing (hn _ _) (hn _ _) (hn _ _) (hn _ _) he' hz hy
        rcases hk with rfl|rfl
        · exact both.1
        · exact both.2
      · have hx : 0 < allProb (pin p e false) f := by
          rw [hz,mul_zero,add_zero] at hp
          exact pos_of_mul_pos_right hp (sub_nonneg.mpr (p e).property.2)
        have rev : ExactMix (avg (pin p e true) (f i)) (avg (pin p e true) (f j))
            (allProb (pin p e true) f) (avg (pin p e false) (f i))
            (avg (pin p e false) (f j)) (allProb (pin p e false) f) R := by
          refine ⟨he'.2.1,he'.1,?_⟩
          linarith only [he'.2.2]
        have both := vanishing (hn _ _) (hn _ _) (hn _ _) (hn _ _) rev hz hx
        rcases hk with rfl|rfl
        · exact both.1
        · exact both.2

theorem finite_upper {f : Local n} (hf : Valid f) (p : Die n → I) : Upper p f := by
  by_cases h : live p = ∅
  · obtain ⟨z,hz⟩ := pure_law h
    unfold Upper allProb maxSq
    simp only [hz]
    have h0 : 0 ≤ ∏ i, f i z := Finset.prod_nonneg fun i _ => (hf.bound i z).1
    have h1 : (∏ i, f i z) ≤ 1 :=
      Finset.prod_le_one (fun i _ => (hf.bound i z).1) fun i _ => (hf.bound i z).2
    nlinarith only [mul_nonneg h0 (sub_nonneg.mpr h1)]
  · obtain ⟨d,hd⟩ := Finset.nonempty_iff_ne_empty.mpr h
    exact (one_die hf hd (fun b => finite_upper hf (pin p d b))).1
termination_by (live p).card
decreasing_by exact pin_live hd _

#print axioms finite_upper
#print axioms one_die

lemma win_atom {f : Local n} (hf : Valid f) {p : Die n → I} (h : 0 < allProb p f) :
    ∃ z, 0 < mass p z ∧ ∀ i, 0 < f i z := by
  obtain ⟨z,hz,hf'⟩ := avg_pos h
  refine ⟨z,hz,fun i => lt_of_le_of_ne (hf.bound i z).1 ?_⟩
  intro e
  exact hf'.ne' (Finset.prod_eq_zero (Finset.mem_univ i) e.symm)

lemma keep_atom {f : Local n} (hf : Valid f) {p : Die n → I}
    {z : Outcome n} (hz : 0 < mass p z) (hp : ∀ i, 0 < f i z) (d : Die n) :
    0 < allProb (pin p d (z d)) f :=
  avg_atom (g:=fun u => ∏ i, f i u)
    (fun _ => Finset.prod_nonneg fun i _ => (hf.bound i _).1) (pin_mass hz d)
    (Finset.prod_pos fun i _ => hp i)

lemma kill_atom {f : Local n} (hf : Valid f) {p : Die n → I} (ht : Tight p f)
    (hp : 0 < allProb p f) {d : Die n} (hd : d ∈ live p)
    {z : Outcome n} (hz : 0 < mass p z)
    (h : allProb (pin p d (z d)) f = 0) {i : Fin n} (hi : i ∈ d.val) :
    f i z = 0 := by
  have he := ((one_die hf hd (fun _ => finite_upper hf _)).2 ht (z d)).2 hp h i hi
  by_contra hne
  have hj := avg_atom (g := f i) (fun u => (hf.bound i u).1)
    (pin_mass hz d) (lt_of_le_of_ne (hf.bound i z).1 (Ne.symm hne))
  exact hj.ne' he

theorem even_of_tight {f g : Local n} (hf : Valid f) (hg : Valid g)
    (hdis : ∀ i z, f i z * g i z = 0) (hc : ∀ i z, f i z + g i z = 1)
    (p : Die n → I) (hF : 0 < allProb p f) (hG : 0 < allProb p g)
    (tf : Tight p f) (tg : Tight p g) : Even n := by
  classical
  by_cases hex : ∃ d ∈ live p, ∃ b, 0 < allProb (pin p d b) f ∧ 0 < allProb (pin p d b) g
  · obtain ⟨d,hd,b,hf',hg'⟩ := hex
    exact even_of_tight hf hg hdis hc (pin p d b) hf' hg'
      (((one_die hf hd (fun _ => finite_upper hf _)).2 tf b).1)
      (((one_die hg hd (fun _ => finite_upper hg _)).2 tg b).1)
  obtain ⟨x,hx,hxf⟩ := win_atom hf hF
  obtain ⟨y,hy,hyg⟩ := win_atom hg hG
  have killG (d : Die n) (hd : d ∈ live p) : allProb (pin p d (x d)) g = 0 := by
    apply le_antisymm _ (all_nonneg hg _)
    exact not_lt.mp fun h => hex ⟨d,hd,x d,keep_atom hf hx hxf d,h⟩
  have killF (d : Die n) (hd : d ∈ live p) : allProb (pin p d (y d)) f = 0 := by
    apply le_antisymm _ (all_nonneg hf _)
    exact not_lt.mp fun h => hex ⟨d,hd,y d,h,keep_atom hg hy hyg d⟩
  have hu : (live p).biUnion (fun d => d.val) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    by_contra hi
    have eq : f i x = f i y := by
      apply hf.seen
      intro d hd
      by_contra hne
      exact hi (Finset.mem_biUnion.mpr ⟨d,difference hx hy hne,hd⟩)
    have hpos := mul_pos (hxf i) (hyg i)
    rw [eq,hdis] at hpos
    exact lt_irrefl _ hpos
  have hpairs : Set.PairwiseDisjoint (↑(live p)) (fun d : Die n => d.val) := by
    intro d hd e he hde
    apply Finset.disjoint_left.mpr
    intro i hi hj
    let z := Function.update x d (y d)
    have hz : 0 < mass p z := splice_mass hx hy d
    have hz1 : z d = y d := by simp [z]
    have hz2 : z e = x e := by simp [z,hde.symm]
    have fz := kill_atom hf tf hF hd hz (by rw [hz1]; exact killF d hd) hi
    have gz := kill_atom hg tg hG he hz (by rw [hz2]; exact killG e he) hj
    have heq := hc i z
    rw [fz,gz] at heq
    norm_num at heq
  have heq := Finset.card_biUnion hpairs
  rw [hu,Finset.card_univ,Fintype.card_fin] at heq
  have two : ∀ d : Die n, d.val.card = 2 := fun d => d.property
  simp only [two,Finset.sum_const,smul_eq_mul] at heq
  exact ⟨(live p).card,by omega⟩
termination_by (live p).card
decreasing_by exact pin_live hd _

#print axioms even_of_tight

lemma marginal_complement {f g : Local n} (hc : ∀ i z, f i z + g i z = 1)
    (p : Die n → I) (i : Fin n) : avg p (f i) + avg p (g i) = 1 := by
  unfold avg
  rw [← Finset.sum_add_distrib, ← avg_one p]
  unfold avg
  exact Finset.sum_congr rfl fun z _ => by rw [← mul_add,hc]

theorem strict_product {f g : Local n} (hf : Valid f) (hg : Valid g)
    (hdis : ∀ i z, f i z * g i z = 0) (hc : ∀ i z, f i z + g i z = 1)
    (p : Die n → I) (ho : Odd n) :
    allProb p f * allProb p g < ((1:ℝ)/2)^n := by
  have hmax : maxSq p f * maxSq p g ≤ (((1:ℝ)/2)^n)^2 := by
    unfold maxSq
    rw [← Finset.prod_mul_distrib,← pow_mul,mul_comm n, pow_mul]
    have he : (((1:ℝ)/2)^2)^n = ∏ _i : Fin n, ((1:ℝ)/2)^2 := by simp
    rw [he]
    apply Finset.prod_le_prod
    · intro i _
      exact mul_nonneg (avg_nonneg (fun z => (hf.bound i z).1) p)
        (avg_nonneg (fun z => (hg.bound i z).1) p)
    · intro i _
      nlinarith only [congrArg (fun x : ℝ => x^2) (marginal_complement hc p i),
        sq_nonneg (avg p (f i)-avg p (g i))]
  by_contra! h
  have hpos := lt_of_lt_of_le (by positivity : (0:ℝ) < (1/2)^n) h
  have hF := pos_of_mul_pos_left hpos (all_nonneg hg p)
  have hG := pos_of_mul_pos_right hpos (all_nonneg hf p)
  have h1 : (allProb p f)^2 ≤ maxSq p f := finite_upper hf p
  have h2 : (allProb p g)^2 ≤ maxSq p g := finite_upper hg p
  have hlo : (((1:ℝ)/2)^n)^2 ≤ (allProb p f)^2*(allProb p g)^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h _
  have et : Tight p f := by
    apply le_antisymm h1
    by_contra! hlt
    have hh := mul_lt_mul_of_pos_right hlt (sq_pos_of_pos hG)
    exact (not_lt.mpr (hmax.trans hlo))
      (hh.trans_le (mul_le_mul_of_nonneg_left h2 (le_trans (sq_nonneg _) h1)))
  have eg : Tight p g := by
    apply le_antisymm h2
    by_contra! hlt
    have hh := mul_lt_mul_of_pos_left hlt (sq_pos_of_pos hF)
    unfold Tight at et
    rw [et] at hh hlo
    exact (not_lt.mpr (hmax.trans hlo)) hh
  exact (Nat.not_even_iff_odd.mpr ho) (even_of_tight hf hg hdis hc p hF hG et eg)

theorem strict_admissible {t : Table n} (ht : Admissible t)
    (p : Die n → I) (ho : Odd n) :
    headPoly p t * tailPoly p t < ((1:ℝ)/2)^n := by
  let f : Local n := fun i z => (t i (fun d => z d.val) : ℝ)
  let g : Local n := fun i z => 1 - f i z
  have hf : Valid f := by
    constructor
    · intro i z
      exact (t i _).property
    · intro i z u h
      have eq : (fun d : SeenDie n i => z d.val) = fun d => u d.val :=
        funext fun d => h d.val d.property
      unfold f
      rw [eq]
  have hg : Valid g := by
    constructor
    · intro i z
      exact ⟨sub_nonneg.mpr (hf.bound i z).2, sub_le_self _ (hf.bound i z).1⟩
    · intro i z u h
      exact congrArg (fun x => 1-x) (hf.seen i z u h)
  have hdis (i : Fin n) (z : Outcome n) : f i z * g i z = 0 := by
    rcases ht.2 i (fun d => z d.val) with h|h <;> simp [g,f,h]
  have hc (i : Fin n) (z : Outcome n) : f i z + g i z = 1 := by unfold g; ring
  exact strict_product hf hg hdis hc p ho

theorem value_strict_of_odd (ho : Odd n) (hn : 2 ≤ n) :
    value n < Real.sqrt (((1:ℝ)/2)^n) := by
  obtain ⟨⟨p,t⟩,ht,he⟩ := (monotone_max hn).1
  rw [← he]
  change min (headPoly p t) (tailPoly p t) < _
  have h := strict_admissible ht p ho
  by_contra! hle
  obtain ⟨hh,hg⟩ := le_min_iff.mp hle
  have hw := mul_le_mul hh hg (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hh)
  rw [← sq,Real.sq_sqrt (by positivity)] at hw
  exact not_lt.mpr hw h

#print axioms strict_product
#print axioms strict_admissible
#print axioms value_strict_of_odd

end
end OMA.S_matching_pennies_pairwise_shared_dice.BinaryReduction.Rigidity
