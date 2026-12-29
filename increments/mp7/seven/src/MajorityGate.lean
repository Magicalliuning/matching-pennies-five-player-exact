import MajorityCert
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Majority
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section

variable {p : Bias} {t : Tab} {i j k l : Player} {w : ℝ} {b : Bool} {z : Roll}

structure Triple (p : Bias) (i j k l : Player) : Prop where
  first : Link p i j
  second : Link p i k
  third : Link p i l
  jk : j≠k
  jl : j≠l
  kl : k≠l
  all : ∀ d∈ports p i, d=spoke i j ∨ d=spoke i k ∨ d=spoke i l
  x : Mid (p (spoke i j))
  y : Mid (p (spoke i k))
  z : Mid (p (spoke i l))

def Unforced (p : Bias) (t : Tab) (i : Player) :=
  ∀ d∈ports p i, Free p t d

lemma need (H : Least p t (value 7) w) (U : Unforced p t i)
    (hz : 0<mass p z) (hh : 0<person t b i z) {d : Axis} (hd : d∈ports p i) :
    ∃ a∈ports p i, a≠d ∧ z a=b := by
  have h0 : person t b i z=1 := by
    have ht := H.admissible.2 i (fun d => z d.val)
    change output t i z=0 ∨ output t i z=1 at ht
    unfold person at hh ⊢
    cases b <;> rcases ht with he|he <;> simp [he,face] at hh ⊢
  have hn := (U d hd).2 (!b)
  unfold Forces at hn
  push Not at hn
  obtain ⟨y,hy,hy'⟩ := hn
  obtain ⟨a,ha,he,hf⟩ := observed_hit H.admissible hz h0 _ hy
  exact ⟨a,ha,fun heq => hy' (heq ▸ hf),he⟩

lemma majority (T : Triple p i j k l) (H : Least p t (value 7) w)
    (U : Unforced p t i) (hz : 0<mass p z) (hh : 0<person t b i z) :
    (z (spoke i j)=b ∨ z (spoke i k)=b) ∧
    (z (spoke i j)=b ∨ z (spoke i l)=b) ∧ (z (spoke i k)=b ∨ z (spoke i l)=b) := by
  constructor
  · obtain ⟨a,ha,hn,he⟩ := need H U hz hh T.third.ports
    rcases T.all a ha with rfl|rfl|rfl
    · exact .inl he
    · exact .inr he
    exact (hn rfl).elim
  constructor
  · obtain ⟨a,ha,hn,he⟩ := need H U hz hh T.second.ports
    rcases T.all a ha with rfl|rfl|rfl
    · exact .inl he
    · exact (hn rfl).elim
    exact .inr he
  obtain ⟨a,ha,hn,he⟩ := need H U hz hh T.first.ports
  rcases T.all a ha with rfl|rfl|rfl
  · exact (hn rfl).elim
  · exact .inl he
  exact .inr he

def atoms (d e f : Axis) (a b c : Bool) : Kernel :=
  fun z => lamp d a z * lamp e b z * lamp f c z

lemma atoms_mean {d e f : Axis} (h1 : d≠e) (h2 : d≠f) (h3 : e≠f)
    (p : Bias) (a b c : Bool) :
    avg p (atoms d e f a b c) = prob (p d) a*prob (p e) b*prob (p f) c := by
  have hm : Uses ({d,e}:Batch) (fun z => lamp d a z * lamp e b z) := by
    intro z v h
    dsimp only [lamp]
    rw [h d (by simp),h e (by simp)]
  unfold atoms
  rw [hm.indep (lamp_uses _ _) (by simp [h2.symm,h3.symm]),
    (lamp_uses d a).indep (lamp_uses e b) (by simp [h1]),lamp_mass,lamp_mass,lamp_mass]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Majority
