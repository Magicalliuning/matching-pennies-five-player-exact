import MaskRows

/-! Local projections of the original winning events, with no assumption
of an externally selected representative or search filter. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
open BinaryReduction BinaryReduction.Rigidity
open Bundles.Profile (Rows Entry Covers Tight Oriented Hit key book colour label)
open Bundles.Masks (Layout Idx X read assemble assembly works result same read_same)
noncomputable section

open Bundles.Eight (edge)
def wire : Idx → Die 5 :=
  ![edge 0 2 (by decide),edge 0 3 (by decide),edge 0 4 (by decide),
    edge 1 2 (by decide),edge 1 3 (by decide),edge 1 4 (by decide),
    edge 2 3 (by decide),edge 2 4 (by decide),edge 3 4 (by decide),edge 0 1 (by decide)]

structure Frame (p : Bias) (r : Axis) (L : Layout) where
  e : Idx → Axis
  v : Fin 5 → Player
  vInj : Function.Injective v
  ends : ∀ i,(e i).val=(wire i).val.image v
  inj : Function.Injective e
  outside : ∀ j, e j≠r
  liveAt : ∀ i,L.live i=true → e i∈live p
  degree : ∀ i,L.d i=3 ∨ L.d i=4
  distinct : ∀ i,Function.Injective (L.pos i)
  covers : ∀ i j,L.live (L.pos i j)=true ∧ v i∈(e (L.pos i j)).val
  all : ∀ i d, d∈live p → v i∈d.val → ∃ j,e (L.pos i j)=d

variable {p : Bias} {r : Axis} {L : Layout} {t : Tab} {w : ℝ} {R : Rows}

def Listed (L : Layout) (R : Rows) :=
  (∀ i,R i ∈ book (L.d i)) ∧ ∃ c : Idx → ℕ,
    ∀ i (j : Fin (L.d i)),Bundles.Profile.colour (L.d i) (R i).1 (R i).2 j.val=c (L.pos i j)

def Matches (D : Frame p r L) (t : Tab) (R : Rows) :=
  ∀ b x, Wins t p b x → read (assemble L R b) (x ∘ D.e)=true

theorem project_data (h : Least p t (value 7) w) (D : Frame p r L) :
    ∃ R, (∀ i, R i∈book (L.d i)) ∧
      (∀ i (j : Fin (L.d i)), Bundles.Profile.colour (L.d i) (R i).1 (R i).2 j.val =
        label (Wins t p true) (Wins t p false) (D.e (L.pos i j))) ∧ Matches D t R := by
  let a := fun i => D.e ∘ L.pos i
  have ho (i : Fin 5) : Oriented (Wins t p true) (Wins t p false) (a i) := by
    intro x y hx hy
    obtain ⟨d,hd,hi,hx',hy'⟩ := hx.hit hy h.admissible (D.v i)
    obtain ⟨j,hj⟩ := D.all i d hd hi
    exact ⟨j,by simpa only [Hit,a,Function.comp_apply,hj] using And.intro hx' hy'⟩
  have ht (i : Fin 5) : Tight (Wins t p true) (Wins t p false) (a i) := by
    intro j
    obtain ⟨hs,hi⟩ := D.covers i j
    obtain ⟨x,y,hx,hy,_,he⟩ := h.alone (D.liveAt _ hs) hi
    refine ⟨x,y,hx,hy,?_⟩
    intro k hk
    obtain ⟨hs',hi'⟩ := D.covers i k
    exact he _ (D.liveAt _ hs') hi' (fun e0 => hk (D.distinct i (D.inj e0)))
  choose R hr hc using fun i =>
    Bundles.Profile.select (.inr (D.degree i)) (ho i) (ht i)
  refine ⟨R,hr,fun i => (hc i).data,?_⟩
  intro b x hx
  apply (assembly L R b _).mpr
  intro i
  cases b
  · exact (hc i).tails x hx
  exact (hc i).heads x hx

theorem extract (h : Least p t (value 7) w) (D : Frame p r L) :
    ∃ R, Listed L R ∧ Matches D t R := by
  obtain ⟨U,h1,h2,h3⟩ := project_data h D
  exact ⟨U,⟨h1,fun j => label (Wins t p true) (Wins t p false) (D.e j),h2⟩,h3⟩

section
variable {d e : Axis} {u : Idx → Axis} {H : Bool → Bundles.Kernel Idx}

lemma column_after (hr : Decodes t p r) (hre : r≠e)
    (hi : Function.Injective u) (hu : ∀ b z,H b (Sync.join d e z ∘ u) = H b (z ∘ u)) (hur : ∀ j,u j≠r)
    (hh : Sync.Project p t d e u H) (hne : d≠e) (q : Bias) (b : Bool) :
    avg q (Sync.restricted p t d e b) ≤ prob (q r) b * Bundles.avg (q ∘ u) (H b) := by
  have h0 : Bundles.Uses {r} (lamp r b) := by
    intro x y h
    simp [lamp,h r (Finset.mem_singleton_self _)]
  have h1 : Bundles.Uses (Finset.univ.image u) (fun x => H b (x ∘ u)) := by
    intro x y h
    exact congrArg (H b) (funext fun j => h _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have h2 : Disjoint ({r} : Finset Axis) (Finset.univ.image u) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    exact hur j (Finset.mem_singleton.mp hx)
  rw [←Bundles.image_average u hi q,← lamp_mass r b q]
  change Bundles.avg q _ ≤ Bundles.avg q (lamp r b)*_
  rw [←h0.indep h1 h2]
  apply Bundles.bound _ (Sync.at_most _ _ _ _ _)
  · exact fun z => mul_nonneg (lamp_range _ _ _).1 (hh.1 _ _)
  intro z _ hz
  have hv := hr b _ (Sync.hit.mp hz)
  simp only [Sync.join,Function.update_of_ne hre] at hv
  have h1' := hh.2 b _ (Sync.hit.mp hz) (show Sync.join d e z d=Sync.join d e z e by
    simp [Sync.join,hne])
  rw [hu] at h1'
  simp [h1',lamp,hv]

theorem blocked_after (h : Least p t (value 7) w) (hd : d∈live p) (he : e∈live p)
    (hne : d≠e) (hr : Decodes t p r) (hre : r≠e)
    (hi : Function.Injective u) (hu : ∀ b z,H b (Sync.join d e z ∘ u) = H b (z ∘ u)) (hur : ∀ j,u j≠r)
    (hh : Sync.Project p t d e u H) : ¬Bundles.Ordered.Tree 5 Finset.univ (H true) (H false) := by
  intro hs
  obtain ⟨a,hb⟩ := Sync.both h hd he hne
  let q := Function.update p d a
  have h1 (b : Bool) : value 7 < prob (q r) b * Bundles.avg (q ∘ u) (H b) :=
    (hb b).trans_le (column_after hr hre hi hu hur hh hne q b)
  obtain ⟨p',t',h2,h3⟩ := Bundles.Ordered.run hs (q ∘ u)
  obtain ⟨p₁,t₁,S,hS,_,hc⟩ := OddKernel.embed_to_n (by decide : 5≤7) p' t'
  have hcol (b : Bool) : value 7 < prob (q r) b * SignedPair.col p₁ t₁ S b := by
    rw [hc]
    apply (h1 b).trans_le
    apply mul_le_mul_of_nonneg_left _ (prob_nonneg _ _)
    cases b
    · exact h3
    exact h2
  obtain ⟨f,hf,h4,h5⟩ := SignedPair.realize p₁ t₁ (q r) 1 (by omega : 7=S.card+2*1)
  have hg : value 7 < min (probAllHeads f) (probAllTails f) := by
    rw [h4,h5,pow_one,pow_one]
    exact lt_min (hcol true) (hcol false)
  exact hg.not_ge (le_csSup (payoffs_bounded 7) ⟨f,hf,rfl⟩)

end

theorem deny (h : Least p t (value 7) w) {D : Frame p r L} (hr : Decodes t p r)
    (hm : Matches D t R) (i j : Idx) (P : Bundles.Masks.Proof) :
    works L R i j P=false := by
  apply Bool.eq_false_iff.mpr
  intro he
  simp only [works,Bool.and_eq_true] at he
  have hn := (Bundles.Masks.Sample.correct _ he.2)
  have h0 := he.2
  simp only [Bundles.Masks.Sample.ok,Bool.and_eq_true,bne_iff_ne,result] at h0
  let F := (result L R i j P).count
  have hh : Sync.Project p t (D.e i) (D.e j) D.e F := by
    constructor
    · intro b z
      unfold F Bundles.Masks.Sample.count Bundles.ind
      dsimp
      split_ifs <;> norm_num
    intro b x hx h1
    have eq : Bundles.Ordered.equal i j (x ∘ D.e)= x ∘ D.e := by
      unfold Bundles.Ordered.equal
      change Function.update (x ∘ D.e) j (x (D.e i))=_
      rw [h1]
      exact Function.update_eq_self _ _
    have h2 := hm b x hx
    cases b <;> simp only [F,Bundles.Masks.Sample.count,Function.comp_apply,result,
      Bool.false_eq_true,↓reduceIte,read_same,eq,h2,Bundles.ind]
  have heq (z : Roll) : Bundles.Ordered.equal i j (Sync.join (D.e i) (D.e j) z ∘ D.e) =
      Bundles.Ordered.equal i j (z ∘ D.e) := by
    have hne : D.e i≠D.e j := D.inj.ne h0.1.1
    funext k
    by_cases hk : k=j
    · simp [Bundles.Ordered.equal,hk,Sync.join,hne]
    simp [Bundles.Ordered.equal,hk,Sync.join,D.inj.ne hk]
  have hat (b : Bool) (z : Roll) : F b (Sync.join (D.e i) (D.e j) z ∘ D.e) = F b (z ∘ D.e) := by
    simp only [F,Bundles.Masks.Sample.count,result,read_same,Function.comp_apply,heq]
  exact blocked_after h (D.liveAt _ he.1.1) (D.liveAt _ he.1.2)
    (fun e0 => h0.1.1 (D.inj e0)) hr (D.outside j).symm D.inj
    hat D.outside hh hn

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
