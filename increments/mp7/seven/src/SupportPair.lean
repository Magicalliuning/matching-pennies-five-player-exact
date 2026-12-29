import SupportBinary
import TipNetwork

/-! Integrate the outside players' private incident bits, so a new
independent pair can be tested on a strictly smaller support. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.StrictPair
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section
variable {p : Bias} {t : Tab} {w : ℝ} {d : Axis} {i j l : Player} {b : Bool}

def rows (t : Tab) (p : Bias) (d : Axis) (b : Bool) : Local 7 :=
  fun i z => if i∈d.val then lamp d b z else screen t p b d.valᶜ i z

lemma rows_valid (t : Tab) (p : Bias) (d : Axis) (b : Bool) : Valid (rows t p d b) := by
  constructor
  · intro i z
    unfold rows
    split
    · exact lamp_range _ _ _
    exact (screen_valid _ _ _ _).bound _ _
  intro i x y he
  unfold rows
  split
  · next hi => simp [lamp,he _ hi]
  exact (screen_valid _ _ _ _).seen _ _ _ he

lemma complement (t : Tab) (p : Bias) (d : Axis) :
    (fun i z => 1-rows t p d true i z)=rows t p d false := by
  funext i z
  unfold rows
  by_cases hi : i∈d.val
  · cases h : z d <;> simp [hi,lamp,h]
  simp only [hi,↓reduceIte]
  exact congrFun (congrFun (screen_compl t p true d.valᶜ) i) z

lemma inside (t : Tab) (p : Bias) (G : Team) (b : Bool) (i : Player) :
    Uses (internal G) (screen t p b G i) := by
  intro z y he
  have h (x : Roll) : patch (internal G) x z=patch (internal G) x y := by
    funext d
    by_cases hd : d∈internal G
    · simp [patch,hd,he d hd]
    simp [patch,hd]
  simp only [screen,h]

lemma excludes (d : Axis) : d∉internal d.valᶜ := by
  intro h
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<d.val.card by rw [d.property];decide)
  exact Finset.mem_compl.mp ((Finset.mem_filter.mp h).2 hi) hi

lemma payoff (t : Tab) (p : Bias) (d : Axis) (a : I) (b : Bool) :
    allProb (Function.update p d a) (rows t p d b)=prob a b*avg p (raw t b d.valᶜ) := by
  let F := fun z => ∏ i∈d.valᶜ, screen t p b d.valᶜ i z
  have hF : Uses (internal d.valᶜ) F := by
    intro x y he
    exact Finset.prod_congr rfl fun i _ => inside t p _ b i _ _ he
  have hh : Ignores F d := fun x y he => hF x y fun e he' =>
    he _ (fun heq => excludes d (heq ▸ he'))
  have h0 : (fun z => ∏ i, rows t p d b i z) = fun z => lamp d b z * F z := by
    funext z
    have hd : Disjoint d.val d.valᶜ :=
      Finset.disjoint_left.mpr fun _ h h' => Finset.mem_compl.mp h' h
    rw [←Finset.union_compl d.val,Finset.prod_union hd]
    congr 1
    · rw [Finset.prod_congr rfl (g:=fun _ => lamp d b z)
        (fun i hi => by simp [rows,hi]),Finset.prod_const,d.property]
      cases b <;> cases he : z d <;> norm_num [lamp,he]
    apply Finset.prod_congr rfl
    intro i hi
    simp [rows,Finset.mem_compl.mp hi]
  rw [allProb,h0,(lamp_uses d b).indep hF (by simpa using excludes d),
    lamp_mass,Function.update_self,hh.change]
  exact congrArg (fun u => prob a b*u) (raw_screen t p b d.valᶜ)

def smaller (p : Bias) (d : Axis) (i : Player) : Batch :=
  insert d (live p \ ports p i)

lemma size (hi : Internal p i) (d : Axis) :
    (smaller p d i).card < (live p).card := by
  have h := Finset.card_insert_le d (live p \ ports p i)
  rw [Finset.card_sdiff_of_subset (show ports p i⊆live p from Finset.filter_subset _ _)] at h
  have hh := Finset.card_le_card (show ports p i⊆live p from Finset.filter_subset _ _)
  unfold Internal at hi
  unfold smaller
  omega

lemma cover (ht : Least p t (value 7) w) (hi : Internal p i) (hd : i∈d.val) :
    Sparse.Covers (smaller p d i) := by
  intro j
  by_cases hj : j∈d.val
  · exact ⟨d,Finset.mem_insert_self _ _,hj⟩
  have hji : i≠j := fun h => hj (h ▸ hd)
  obtain ⟨e,he,hje⟩ := ht.incident j
  by_cases hie : i∈e.val
  · have hlink : Link p i j := ⟨hji,by rwa [←spoke_only hji hie hje]⟩
    obtain ⟨u,hu,hne⟩ := Finset.exists_mem_ne (hlink.raise ht hi) e
    obtain ⟨hu,hju⟩ := Finset.mem_filter.mp hu
    have hiu : i∉u.val := fun h0 =>
      hne ((spoke_only hji h0 hju).trans (spoke_only hji hie hje).symm)
    exact ⟨u,Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
      ⟨hu,fun hh => hiu (Finset.mem_filter.mp hh).2⟩),hju⟩
  exact ⟨e,Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
    ⟨he,fun hh => hie (Finset.mem_filter.mp hh).2⟩),hje⟩

lemma depends (t : Tab) (p : Bias) (hi : i∈d.val) (a : I) (j : Player) (x y : Roll)
    (h : ∀ e∈smaller p d i, x e=y e)
    (ho : ∀ e∉live (Function.update p d a), x e=y e) :
    rows t p d true j x=rows t p d true j y := by
  unfold rows
  split
  · simp [lamp,h d (Finset.mem_insert_self _ _)]
  apply inside
  intro e he
  by_cases hl : e∈live (Function.update p d a)
  swap
  · exact ho e hl
  have hd : e≠d := fun heq => excludes d (heq ▸ he)
  have h0 : e∈live p := by
    rw [mem_live,Function.update_of_ne hd] at hl
    exact mem_live.mpr hl
  have hu : i∉e.val := fun hie => Finset.mem_compl.mp ((Finset.mem_filter.mp he).2 hie) hi
  exact h e (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
    ⟨h0,fun hh => hu (Finset.mem_filter.mp hh).2⟩))

theorem strict (ht : Least p t (value 7) w) (hi : Internal p i) (hd : i∈d.val) (a : I) :
    min ((a:ℝ)*avg p (raw t true d.valᶜ))
      ((1-(a:ℝ))*avg p (raw t false d.valᶜ)) < value 7 := by
  obtain ⟨q,u,ha,hs,hH,hT⟩ := Sparse.binary (Function.update p d a) (rows_valid t p d true)
    (cover ht hi hd) (depends t p hd a)
  rw [complement,payoff] at hT
  rw [payoff] at hH
  exact lt_of_le_of_lt (min_le_min hH hT)
    (ht.minimal q (lt_of_le_of_lt (Finset.card_le_card hs) (size hi d)) u ha)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.StrictPair
