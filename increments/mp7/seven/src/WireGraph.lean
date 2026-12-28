import FirstFailure
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section

def Link (p : Bias) (i j : Player) : Prop := i≠j ∧ spoke i j ∈ live p
open Classical in
def edge (p : Bias) (b : Bool) (i j : Player) :=
  if Link p i j then prob (p (spoke i j)) b else 1
def outside (i j : Player) : Team := ({i,j} : Team)ᶜ
def load (p : Bias) (b : Bool) (i : Player) (G : Team) :=
  ∏ k ∈ G, edge p b i k
def Plain (p : Bias) (t : Tab) (i : Player) (b : Bool) :=
  ∀ a ∈ ports p i, Forces t p a b

variable {p : Bias} {t : Tab} {d : Axis} {i j k l u : Player} {b : Bool} {w : ℝ} {S : Team}

lemma Link.flip (h : Link p i j) : Link p j i :=
  ⟨h.1.symm,by rw [spoke_symm h.1];exact h.2⟩
lemma Link.eq (h : Link p i j) : edge p b i j = prob (p (spoke i j)) b := by
  unfold edge;rw [if_pos h]
lemma Link.lt (h : Link p i j) : edge p b i j < 1 := by
  rw [h.eq]
  exact (prob_live h.2 _).2
lemma link_of_lt (h : edge p b i j < 1) : Link p i j := by
  by_contra hn
  simp [edge,hn] at h

lemma edge_symm (p : Bias) (b : Bool) (i j : Player) :
    edge p b i j=edge p b j i := by
  by_cases h : Link p i j
  · rw [h.eq,h.flip.eq,spoke_symm h.1]
  · have hh : ¬ Link p j i := fun he => h he.flip
    simp [edge,h,hh]
lemma edge_self (p : Bias) (b : Bool) (i : Player) : edge p b i i = 1 := by
  simp [edge,Link]
lemma edge_pos (p : Bias) (b : Bool) (i j : Player) : 0 < edge p b i j := by
  unfold edge
  split
  · next h => exact (prob_live h.2 _).1
  · exact zero_lt_one
lemma edge_le (p : Bias) (b : Bool) (i j : Player) : edge p b i j ≤ 1 := by
  unfold edge
  split
  · exact (prob_range _ _).2
  · exact le_rfl

lemma load_pos (p : Bias) (b : Bool) (i : Player) (G : Team) : 0 < load p b i G :=
  Finset.prod_pos fun _ _ => edge_pos _ _ _ _
lemma load_le (p : Bias) (b : Bool) (i : Player) (G : Team) : load p b i G ≤ 1 :=
  Finset.prod_le_one (fun _ _ => (edge_pos _ _ _ _).le) (fun _ _ => edge_le _ _ _ _)

lemma load_take (p : Bias) (b : Bool) (i : Player) (hj : j ∈ S) :
    load p b i S=edge p b i j*load p b i (S.erase j) :=
  (Finset.mul_prod_erase S _ hj).symm

lemma load_one (p : Bias) (b : Bool) (i : Player) (hj : j ∈ S) :
    load p b i S ≤ edge p b i j := by
  rw [load_take _ _ _ hj]
  exact mul_le_of_le_one_right (edge_pos _ _ _ _).le (load_le _ _ _ _)

lemma load_two (p : Bias) (b : Bool) (i : Player) (hj : j ∈ S) (hk : k ∈ S)
    (hne : k≠j) : load p b i S ≤ edge p b i j*edge p b i k := by
  rw [load_take _ _ _ hj]
  exact mul_le_mul_of_nonneg_left (load_one _ _ _ (Finset.mem_erase.mpr ⟨hne,hk⟩))
    (edge_pos _ _ _ _).le

lemma Link.ports (h : Link p i j) : spoke i j ∈ Wire.ports p i :=
  Finset.mem_filter.mpr ⟨h.2,by simp [spoke,h.1]⟩

lemma spoke_eq (hd : d ∈ ports p i) :
    ∃ j, Link p i j ∧ spoke i j=d := by
  obtain ⟨he,hi⟩ := Finset.mem_filter.mp hd
  obtain ⟨j,hij,hp⟩ := other_vertex hi
  have hv : d=spoke i j := spoke_only hij hi (by rw [hp];simp)
  exact ⟨j,⟨hij,hv ▸ he⟩,hv.symm⟩

lemma weight_load (p : Bias) (b : Bool) (i : Player) : weight p b i = load p b i Finset.univ := by
  classical
  unfold weight probSet load edge
  rw [←Finset.prod_filter]
  symm
  apply Finset.prod_bij (fun j _ => spoke i j)
  · exact fun j hj => Link.ports (Finset.mem_filter.mp hj).2
  · intro j hj k hk hh
    have h1 : Link p i j := (Finset.mem_filter.mp hj).2
    have h2 : Link p i k := (Finset.mem_filter.mp hk).2
    exact spoke_unique (by simp [nbrs,h1.1.symm]) (by simp [nbrs,h2.1.symm]) hh
  · intro d hd
    obtain ⟨j,hj,he⟩ := spoke_eq hd
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,he⟩
  · exact fun _ _ => rfl

lemma load_outside (hij : i≠j) (p : Bias) (b : Bool) :
    weight p b i=edge p b i j*load p b i (outside i j) := by
  have he : (Finset.univ.erase i).erase j=outside i j := by
    ext a
    simp only [Finset.mem_erase,Finset.mem_univ,outside,Finset.mem_compl,
      Finset.mem_insert,Finset.mem_singleton]
    tauto
  rw [weight_load,load_take p b i (Finset.mem_univ i),edge_self,one_mul,
    load_take p b i (Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ j⟩),he]

lemma load_other (hij : i≠j) (p : Bias) (b : Bool) :
    weight p b j=edge p b i j*load p b j (outside i j) := by
  rw [load_outside hij.symm,edge_symm p b j i]
  simp only [outside,Finset.pair_comm j i]

open Classical in
def wire (p : Bias) (i k : Player) : Batch :=
  if Link p i k then {spoke i k} else ∅

lemma one_wire (p : Bias) (b : Bool) (i k : Player) :
    probSet p b (wire p i k)=edge p b i k := by
  by_cases h : Link p i k <;> simp [probSet,wire,edge,h]

lemma wire_member (h : d ∈ wire p i k) : Link p i k ∧ d=spoke i k := by
  by_cases he : Link p i k
  · exact ⟨he,by simpa [wire,he] using h⟩
  · simp [wire,he] at h

lemma wire_ext (hi : i ∉ S) : wire p i k ⊆ extAt S k := by
  intro d hd
  obtain ⟨h,rfl⟩ := wire_member hd
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [spoke,h.1],?_⟩
  intro he
  exact hi ((Finset.mem_filter.mp he).2 (by simp [spoke,h.1]))

lemma wire_disjoint (hne : i≠j) : Disjoint (wire p i k) (wire p j k) := by
  apply Finset.disjoint_left.mpr
  intro d hd hd'
  obtain ⟨h1,h2⟩ := wire_member hd
  obtain ⟨h3,h4⟩ := wire_member hd'
  have he : spoke k i=spoke k j := by
    rw [spoke_symm h1.1,spoke_symm h3.1,h2.symm,h4]
  exact hne (spoke_unique (by simp [nbrs,h1.1]) (by simp [nbrs,h3.1]) he)

lemma double_wire (p : Bias) (b : Bool) (hij : i≠j) (S : Team) :
    (∏ k ∈ S, probSet p b (wire p i k ∪ wire p j k)) =
      load p b i S * load p b j S := by
  unfold load
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  rw [←one_wire p b i k,←one_wire p b j k]
  exact Finset.prod_union (wire_disjoint hij)

lemma Plain.arm (hi : Plain p t i b) (hd : d ∈ wire p i k) : Forces t p d b := by
  obtain ⟨h,rfl⟩ := wire_member hd
  exact hi _ h.ports

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
