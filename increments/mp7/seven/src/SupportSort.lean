import Pareto

/-! Pareto domination using only a prescribed edge cover. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.BinaryReduction.Sparse
open MeasureTheory Rigidity Pareto
noncomputable section
variable {n : ℕ} {S T : Finset (Die n)} {q : Global n}

def On (S : Finset (Die n)) (q : Global n) : Prop :=
  ∀ i x y, (∀ d∈S, x d=y d) → q i x=q i y

def Covers (S : Finset (Die n)) : Prop := ∀ i : Fin n, ∃ d∈S, i∈d.val

lemma On.sort {d : Die n} (h : On S q) (hd : d∈S) : On S (sorted d q) := by
  intro i x y he
  have hh : ave d (q i) x=ave d (q i) y := by
    unfold ave
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun t => congrArg Subtype.val (h i _ _ ?_)
    intro e hu
    by_cases hm : e=d
    · simp [fresh,hm]
    simp [fresh,hm,he e hu]
  by_cases hi : i∈d.val
  · simp only [sorted,if_pos hi,hh,he d hd]
  simpa only [sorted,if_neg hi] using h i x y he

lemma sort_only (hm : ∀ i, Measurable (q i)) (hv : Visible q) (h : On S q) (ht : T⊆S) :
    ∃ r : Global n, (∀ i, Measurable (r i)) ∧ Visible r ∧ IncOn T r ∧
      PureOn T r ∧ On S r ∧ (∀ s, eventValue s q ≤ eventValue s r) := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨q,hm,hv,?_,by simp [PureOn],h,fun _ => le_rfl⟩
    intro i u v _ he
    rw [show u=v from funext fun d => he d (Finset.notMem_empty _)]
  | @insert d T _ ih =>
    obtain ⟨hd,hu⟩ := Finset.insert_subset_iff.mp ht
    obtain ⟨r,hr,hw,hs,hp,ho,hg⟩ := ih hu
    exact ⟨sorted d r,sorted_meas d hr,sorted_visible d hw,sorted_inc d hw hs hr,
      sorted_pure d hp,ho.sort hd,fun s => (hg s).trans (sorted_gain d hr hw s)⟩

def blank (S : Finset (Die n)) (u : Ω n) : Ω n := fun d => if d∈S then u d else 0

lemma Inc (ho : On S q) (hi : IncOn S q) (i : Fin n) : Monotone (q i) := by
  intro u v he
  have eq (z : Ω n) : q i z=q i (blank S z) := ho i z _ fun d hd => by simp [blank,hd]
  rw [eq u,eq v]
  apply hi
  · intro d
    unfold blank
    split
    · exact he d
    exact le_rfl
  intro d hd
  simp [blank,hd]

theorem approximate {a b : ℝ} (hm : ∀ i, Measurable (q i)) (hv : Visible q)
    (h : On S q) (hc : Covers S) (ha : a<eventValue true q) (hb : b<eventValue false q) :
    ∃ (p : Die n → I) (t : Table n), Admissible t ∧ (∀ d∉S, p d=0) ∧
      a<headPoly p t ∧ b<tailPoly p t := by
  obtain ⟨r,hr,vr,ir,pr,ho,hg⟩ := sort_only hm hv h (Finset.Subset.refl _)
  obtain ⟨z,_,hs,_,h1,h2⟩ := compress_both Finset.univ
    (f:=fun u => ∏ i, face true (r i u)) (g:=fun u => ∏ i, face false (r i u))
    (Finset.measurable_prod _ fun i _ => (face_meas true).comp (hr i))
    (Finset.measurable_prod _ fun i _ => (face_meas false).comp (hr i))
    (fun u => unit_prod fun i => face_range true (r i u))
    (fun u => unit_prod fun i => face_range false (r i u))
    (ha.trans_le (hg true)) (hb.trans_le (hg false))
  choose p x y hxy he using fun d => hs d (Finset.mem_univ d)
  let t : Table n := fun i v => r i (fill i x y v)
  have had : Admissible t := by
    refine ⟨fun i => (Inc ho ir i).comp (fill_mono i hxy),?_⟩
    intro i w
    obtain ⟨d,hd,hi⟩ := hc i
    exact pr d hd i hi _
  have eq (i : Fin n) (u : Ω n) :
      bprofile (blank S p) t i (fun d => u d.val) = r i (reindex z u) := by
    have h0 (v : Ω n) : r i v=r i (blank S v) := ho _ _ _ fun d hd => by simp [blank,hd]
    unfold bprofile t
    rw [h0,h0 (reindex z u)]
    apply vr
    intro d hd
    by_cases hs' : d∈S
    · by_cases hx : u d ≤ p d <;> simp [blank,hs',fill,hd,reindex,he,choose,hx]
    simp [blank,hs']
  refine ⟨blank S p,t,had,fun d hd => by simp [blank,hd],?_⟩
  rw [←head_eq,←tail_eq]
  unfold probAllHeads probAllTails
  simp only [eq]
  exact ⟨h1,h2⟩

theorem dominate (hm : ∀ i, Measurable (q i)) (hv : Visible q) (h : On S q)
    (hc : Covers S) :
    ∃ (p : Die n → I) (t : Table n), Admissible t ∧ live p⊆S ∧
      eventValue true q ≤ headPoly p t ∧ eventValue false q ≤ tailPoly p t := by
  let M := {z : Param n | Admissible z.2 ∧ ∀ d∉S, z.1 d=0}
  have hM : IsClosed M := by
    have he : M={z : Param n | Admissible z.2} ∩
        ⋂ d : Die n, ⋂ (_ : d∉S), {z : Param n | z.1 d=0} := by
      ext z
      simp [M]
    rw [he]
    exact (admissible_closed n).inter (isClosed_iInter fun d => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_apply d).comp continuous_fst) continuous_const)
  have hn : M.Nonempty :=
    ⟨(fun _ => 0,fun _ _ => 0),⟨fun _ _ _ _ => le_rfl,fun _ _ => .inl rfl⟩,fun _ _ => rfl⟩
  let margin := fun z : Param n =>
    min (headPoly z.1 z.2-eventValue true q) (tailPoly z.1 z.2-eventValue false q)
  have hh : Continuous margin :=
    ((both_cont (n:=n)).1.sub continuous_const).min
      ((both_cont (n:=n)).2.sub continuous_const)
  obtain ⟨z,hz,hmax⟩ := hM.isCompact.exists_isMaxOn hn hh.continuousOn
  have h0 : 0≤margin z := by
    by_contra! hneg
    obtain ⟨a,t,ht,ho,hA,hB⟩ := approximate (a:=margin z+eventValue true q)
      (b:=margin z+eventValue false q) hm hv h hc (by linarith) (by linarith)
    have he := hmax (show (a,t)∈M from ⟨ht,ho⟩)
    exact (not_lt.mpr he) (lt_min_iff.mpr ⟨lt_sub_iff_add_lt.mpr hA,lt_sub_iff_add_lt.mpr hB⟩)
  obtain ⟨h1,h2⟩ := le_min_iff.mp h0
  refine ⟨z.1,z.2,hz.1,?_,sub_nonneg.mp h1,sub_nonneg.mp h2⟩
  intro d hd
  by_contra hu
  have hh' := (mem_live.mp hd).1
  rw [hz.2 d hu] at hh'
  exact (lt_irrefl (0:ℝ)) hh'

end
end OMA.S_matching_pennies_pairwise_shared_dice.BinaryReduction.Sparse
