import Anchor
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
def Uniform (p : Bias) (t : Tab) (b : Bool) := ∀ d ∈ live p, Forces t p d b

variable {p : Bias} {t : Tab} {w : ℝ} {d : Axis} {b : Bool} {i j k : Player}

lemma Uniform.plain (h : Uniform p t b) (i : Player) : Plain p t i b :=
  fun d hd => h d (Finset.mem_filter.mp hd).1

lemma Uniform.prob_eq (h : Uniform p t b) (ht : Least p t (value 7) w) :
    probSet p b (live p) = value 7 := by
  obtain ⟨x,hx⟩ := ht.winning b
  have hw : winMass t b p = value 7 := by cases b;exact ht.balancedT;exact ht.balancedH
  rw [←hw,←stamp_avg]
  unfold winMass avg
  apply Finset.sum_congr rfl
  intro z _
  rcases (mass_good p z).eq_or_lt with hz|hz
  · rw [←hz,zero_mul,zero_mul]
  by_cases he : ∀ d ∈ live p, z d=b
  · have hzx : z=x := by
      funext d
      by_cases hd : d ∈ live p
      · rw [he d hd,h d hd x hx]
      exact Classical.byContradiction (fun hne => hd (difference hz hx.1 hne))
    subst z
    have h1 : stamp b (live p) x=1 :=
      Finset.prod_eq_one (fun d hd => by simp [lamp,he d hd])
    have h2 : win t b x=1 :=
      Finset.prod_eq_one (fun i _ => hx.person_one ht.admissible i)
    rw [h1,h2]
  push Not at he
  obtain ⟨d,hd,hd'⟩ := he
  have h0 : stamp b (live p) z=0 :=
    Finset.prod_eq_zero hd (by simp [lamp,hd'])
  have h1 : win t b z=0 := by
    have hh : 0 ≤ win t b z := Finset.prod_nonneg fun _ _ => (face_range _ _).1
    exact le_antisymm (le_of_not_gt (fun hv => hd' (h d hd z ⟨hz,hv⟩))) hh
  rw [h0,h1]

lemma weight_product (p : Bias) (b : Bool) :
    ∏ i, weight p b i = probSet p b (live p)^2 := by
  have h (a : Axis) : (∏ i : Player, if i∈a.val then prob (p a) b else 1) = prob (p a) b ^ 2 := by
    rw [←Finset.prod_filter]
    have he : Finset.univ.filter (fun i => i∈a.val)=a.val := by ext i;simp
    rw [he,Finset.prod_const,a.property]
  unfold weight probSet ports
  simp only [Finset.prod_filter]
  rw [Finset.prod_comm]
  simp only [h,Finset.prod_pow]

theorem Uniform.weight_big (h : Uniform p t b) (ht : Least p t (value 7) w) :
    4/9 < side w b := by
  have hh : ∏ i, weight p b i ≤ ∏ _i : Player, side w b :=
    Finset.prod_le_prod (fun i _ => by rw [weight_load];exact (load_pos _ _ _ _).le)
      (fun i _ => weight_upper ht (h.plain i))
  rw [weight_product,h.prob_eq ht,Finset.prod_const] at hh
  change value 7 ^ 2 ≤ side w b ^ 7 at hh
  by_contra! hn
  have hu := pow_le_pow_left₀ (side_pos ht.weight b).le hn 7
  linarith only [hh,hu,necessary_product]

lemma neighbor (ht : Least p t (value 7) w) (i : Player) : ∃ j, Link p i j := by
  obtain ⟨d,hd,hi⟩ := ht.incident i
  obtain ⟨j,hj,_⟩ := spoke_eq (d:=d) (p:=p) (i:=i) (Finset.mem_filter.mpr ⟨hd,hi⟩)
  exact ⟨j,hj⟩

lemma some_internal (ht : Least p t (value 7) w) : ∃ i, Internal p i := by
  choose f hf using neighbor ht
  obtain ⟨i,hi⟩ := odd_path f (fun i => (hf i).1)
  exact ⟨f i,(hf _).internal_of_shared (hf i).flip hi⟩

def MinimalEdge (p : Bias) (b : Bool) (i j : Player) :=
  Link p i j ∧ Internal p i ∧ ∀ a c, Link p a c → Internal p a → edge p b i j ≤ edge p b a c

lemma min_edge (ht : Least p t (value 7) w) (b : Bool) : ∃ i j, MinimalEdge p b i j := by
  classical
  let S := Finset.univ.filter (fun u : Player × Player => Link p u.1 u.2 ∧ Internal p u.1)
  obtain ⟨i,hi⟩ := some_internal ht
  obtain ⟨j,hij⟩ := neighbor ht i
  have hn : S.Nonempty := ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij,hi⟩⟩
  obtain ⟨⟨u,v⟩,hu,hv⟩ := Finset.exists_min_image S (fun z => edge p b z.1 z.2) hn
  obtain ⟨h1,h2⟩ := (Finset.mem_filter.mp hu).2
  exact ⟨u,v,h1,h2,fun a c hh he => hv (a,c) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh,he⟩)⟩

lemma MinimalEdge.flip (h : MinimalEdge p b i j) (ht : Least p t (value 7) w) :
    MinimalEdge p b j i :=
  ⟨h.1.flip,h.1.raise ht h.2.1,fun a c hc ha => by rw [edge_symm p b j i];exact h.2.2 a c hc ha⟩

def Tip (p : Bias) (i j k : Player) := ∀ u, Link p i u → u=j ∨ u=k

lemma MinimalEdge.tip (h : MinimalEdge p b i j) (ht : Least p t (value 7) w)
    (hu : Uniform p t b) (ha : Anchor p w b i j k) : Tip p i j k := by
  intro l hl
  by_cases he : l=j
  · exact .inl he
  obtain ⟨u,hg⟩ := choose_anchor ht hl (hu.plain i) (hu.plain l) h.2.1
  have hj : j=u := by
    by_contra hn
    have h0 := hg.less ha.ij.1.symm (Ne.symm he) hn
    exact h0.not_ge (h.2.2 l u hg.jk hg.deep.2.1)
  subst u
  exact .inr (hg.trans ha)

lemma Tip.sides (ht : Tip p i j k) {a : Axis} (ha : a ∈ live p) (hi : i ∈ a.val) :
    a=spoke i j ∨ a=spoke i k := by
  obtain ⟨u,h,he⟩ := spoke_eq (d:=a) (p:=p) (i:=i) (Finset.mem_filter.mpr ⟨ha,hi⟩)
  rcases ht u h with rfl|rfl
  · exact .inl he.symm
  · exact .inr he.symm

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
