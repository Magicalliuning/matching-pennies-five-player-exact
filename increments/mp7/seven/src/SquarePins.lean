import Alternating
import ResidualWitness

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
open SharedDice.Alternating
noncomputable section

/-- Two disjoint matchings with the same four endpoints. -/
structure SquareEdges where
  a : Axis
  c : Axis
  d : Axis
  e : Axis
  ac : a≠c
  ad : a≠d
  ae : a≠e
  cd : c≠d
  ce : c≠e
  de : d≠e
  first : Disjoint a.val c.val
  second : Disjoint d.val e.val
  same : a.val ∪ c.val = d.val ∪ e.val

namespace SquareEdges
variable (s : SquareEdges)
variable {p : Bias} {t : Tab} {b : Bool} {w : ℝ}

def axes : Batch := {s.a,s.c,s.d,s.e}
def store {α : Type} (z : Axis → α) (i j k l : α) : Axis → α :=
  Function.update (Function.update (Function.update (Function.update z s.e l) s.d k) s.c j) s.a i

lemma outside {α : Type} (z : Axis → α) (i j k l : α) {f : Axis} (hf : f∉s.axes) :
    s.store z i j k l f=z f := by
  simp only [axes,Finset.mem_insert,Finset.mem_singleton,not_or] at hf
  simp only [store,Function.update_of_ne hf.1,Function.update_of_ne hf.2.1,
    Function.update_of_ne hf.2.2.1,Function.update_of_ne hf.2.2.2]

lemma inside {α : Type} (z : Axis → α) (i j k l : α) :
    s.store z i j k l s.a=i ∧ s.store z i j k l s.c=j ∧
    s.store z i j k l s.d=k ∧ s.store z i j k l s.e=l := by
  simp [store,s.ac.symm,s.ad.symm,s.ae.symm,s.cd.symm,s.ce.symm,s.de.symm]

def sign (b i : Bool) := if i then b else !b
def row (z : Roll) (b i j k l : Bool) :=
  s.store z (sign b i) (sign b j) (sign b k) (sign b l)

lemma support_row (hs : s.axes⊆live p) {z : Roll} (hz : 0<mass p z) (b i j k l : Bool) :
    0<mass p (s.row z b i j k l) := by
  apply support.mpr
  intro f
  by_cases hf : f∈s.axes
  · exact (prob_live (hs hf) _).1
  rw [row,s.outside _ _ _ _ _ hf]
  exact support.mp hz f

def column (p : Bias) (b : Bool) (g : Kernel) : Four :=
  fun i j k l => avg p (fun z => g (s.row z b i j k l))

lemma split_bit (p : Bias) (f : Axis) (q : I) (b : Bool) (g : Kernel) :
    avg (Function.update p f q) g=
      mean (prob q b) (fun i => avg p (fun z => g (Function.update z f (sign b i)))) := by
  rw [avg_split _ f]
  cases b <;> simp only [mean,sign,prob,Bool.false_eq_true,↓reduceIte,Bool.not_false,Bool.not_true,
    Extra.update_pin,pin,Function.update_self,Function.update_idem] <;> ring

theorem average (p : Bias) (b : Bool) (i j k l : I) (g : Kernel) :
    avg (s.store p i j k l) g=
      quad (prob i b) (prob j b) (prob k b) (prob l b) (s.column p b g) := by
  unfold store
  simp only [split_bit _ _ _ b]
  rfl

lemma original (p : Bias) (b : Bool) (g : Kernel) :
    avg p g=quad (prob (p s.a) b) (prob (p s.c) b) (prob (p s.d) b)
      (prob (p s.e) b) (s.column p b g) := by
  simpa only [store,Function.update_eq_self] using
    s.average p b (p s.a) (p s.c) (p s.d) (p s.e) g

lemma closed_bias (b : Bool) {x : ℝ} (hx : x∈Set.Ioc (0:ℝ) 1) :
    ∃ q : I, prob q b=x := by
  let v : I := ⟨x,hx.1.le,hx.2⟩
  exact ⟨Extra.orient b v,by cases b <;> simp [Extra.orient,v,prob,Optimality.flip]⟩

lemma realize (p : Bias) (b : Bool) (hs : s.axes⊆live p)
    {x y u v : ℝ} (he : Boundary x y u v) :
    ∃ q : Bias, (live q).card<(live p).card ∧
      ∀ g : Kernel, avg q g = quad x y u v (s.column p b g) := by
  obtain ⟨hx,hy,hu,hv,h1⟩ := he
  obtain ⟨a,ha⟩ := closed_bias b hx
  obtain ⟨c,hc⟩ := closed_bias b hy
  obtain ⟨d,hd⟩ := closed_bias b hu
  obtain ⟨e,hE⟩ := closed_bias b hv
  let q := s.store p a c d e
  have hq : live q⊆live p := by
    intro f hf
    by_cases hh : f∈s.axes
    · exact hs hh
    apply mem_live.mpr
    rw [←s.outside p a c d e hh]
    exact mem_live.mp hf
  have hf : ∃ f∈s.axes, prob (q f) b=1 := by
    obtain ⟨h2,h3,h4,h5⟩ := s.inside p a c d e
    unfold q
    rcases h1 with h|h|h|h
    · exact ⟨s.a,by simp [axes],by rw [h2,ha,h]⟩
    · exact ⟨s.c,by simp [axes],by rw [h3,hc,h]⟩
    · exact ⟨s.d,by simp [axes],by rw [h4,hd,h]⟩
    exact ⟨s.e,by simp [axes],by rw [h5,hE,h]⟩
  obtain ⟨f,hf,hf'⟩ := hf
  refine ⟨q,Finset.card_lt_card ⟨hq,fun h => (prob_live (h (hs hf)) b).2.ne hf'⟩,?_⟩
  intro g
  rw [←ha,←hc,←hd,←hE]
  exact s.average p b a c d e g

end SquareEdges
end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
