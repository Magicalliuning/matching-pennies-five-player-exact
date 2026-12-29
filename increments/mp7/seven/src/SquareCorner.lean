import SquareFaces
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.SquareEdges
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
open SharedDice.Alternating
noncomputable section
variable (s : SquareEdges)
variable {p : Bias} {t : Tab} {b : Bool} {w : ℝ}

lemma to_zero (ht : Admissible t) (b i j k l : Bool) (z : Roll) :
    win t (!b) (s.row z b i j k l) ≤ win t (!b) (s.row z b i j false false) := by
  have hh : Towards (!b) (s.row z b i j k l) (s.row z b i j false false) := by
    intro f hf
    by_cases hd : f=s.d
    · subst f; exact (s.inside z (sign b i) (sign b j) (!b) (!b)).2.2.1
    by_cases he : f=s.e
    · subst f; exact (s.inside z (sign b i) (sign b j) (!b) (!b)).2.2.2
    have hv : s.row z b i j false false f=s.row z b i j k l f := by
      by_cases h : f=s.a
      · subst f;simp [row,store]
      by_cases h' : f=s.c
      · subst f;simp [row,store,h]
      simp [row,store,h,h',hd,he]
    exact hv.trans hf
  exact hh.on_team ht Finset.univ

lemma both (ht : Admissible t) (b i j : Bool) (z : Roll)
    (h1 : 0<win t (!b) (s.row z b i j true false))
    (h2 : 0<win t (!b) (s.row z b i j false true)) :
    win t (!b) (s.row z b i j true true)=1 := by
  apply Finset.prod_eq_one
  intro m _
  change person t (!b) m _=_
  by_cases hd : m∈s.d.val
  · have he := Finset.disjoint_left.mp s.second hd
    have hh : person t (!b) m (s.row z b i j true true) =
        person t (!b) m (s.row z b i j true false) := by
      apply unchanged_at
      intro f hf
      have hn : f≠s.e := fun h => he (h ▸ hf)
      by_cases a : f=s.a
      · subst f;simp [row,store]
      by_cases c : f=s.c
      · subst f;simp [row,store,a]
      by_cases d : f=s.d
      · subst f;simp [row,store,a,c]
      simp [row,store,a,c,d,hn]
    rw [hh,person,win_support ht h1]
    cases b <;> simp [face]
  have hh : person t (!b) m (s.row z b i j true true) =
      person t (!b) m (s.row z b i j false true) := by
    apply unchanged_at
    intro f hf
    have hn : f≠s.d := fun h => hd (h ▸ hf)
    by_cases a : f=s.a
    · subst f;simp [row,store]
    by_cases c : f=s.c
    · subst f;simp [row,store,a]
    simp [row,store,a,c,hn]
  rw [hh,person,win_support ht h2]
  cases b <;> simp [face]

lemma opposite_corner (ht : Admissible t) (p : Bias) (b i j : Bool) :
    0≤corner (s.column p b (win t (!b)) i j) := by
  let f := fun k l z => win t (!b) (s.row z b i j k l)
  have h0 (z : Roll) : 0≤f true true z-f true false z-f false true z+f false false z := by
    unfold f
    rcases (nn t (!b) (s.row z b i j true false)).eq_or_lt with h1|h1
    · linarith only [h1,s.to_zero ht b i j false true z,nn t (!b) (s.row z b i j true true)]
    rcases (nn t (!b) (s.row z b i j false true)).eq_or_lt with h2|h2
    · linarith only [h2,s.to_zero ht b i j true false z,nn t (!b) (s.row z b i j true true)]
    linarith only [s.both ht b i j z h1 h2,win_unit t (!b) (s.row z b i j true false),
      s.to_zero ht b i j false true z]
  have hh := avg_nonneg h0 p
  rw [avg_add,avg_sub,avg_sub] at hh
  exact hh

theorem good (h : Least p t (value 7) w) (H : s.Forced p t b) :
    Good (s.column p b (win t (!b))) :=
  ⟨fun i j => s.flat h H i j false false (fun z => s.second_off z b i j),
    fun k l => s.flat h H false false k l (fun z => s.first_off z b k l),
    s.opposite_corner h.admissible p b _ _,s.opposite_corner h.admissible p b _ _⟩

/-- A four-cycle of signals necessary for one colour cannot survive
in a global optimum with a minimal number of nondegenerate inputs. -/
theorem impossible (h : Least p t (value 7) w) (H : s.Forced p t b) : False := by
  have ha := prob_live (H.1 (show s.a∈s.axes by simp [axes])) b
  have hc := prob_live (H.1 (show s.c∈s.axes by simp [axes])) b
  have hd := prob_live (H.1 (show s.d∈s.axes by simp [axes])) b
  have he := prob_live (H.1 (show s.e∈s.axes by simp [axes])) b
  obtain ⟨x,y,u,v,h1,h2,h3⟩ := SharedDice.Alternating.remove (s.good h H) ha hc hd he
  obtain ⟨q,hq,hr⟩ := s.realize p b H.1 h1
  have hp : winMass t b q=winMass t b p := by
    unfold winMass
    rw [hr,s.original p b,s.positive_column H,s.positive_column H,h2]
  have hm : winMass t (!b) p≤winMass t (!b) q := by
    unfold winMass
    rw [hr,s.original p b]
    exact h3
  apply (h.minimal q hq t h.admissible).not_ge
  have hH : winMass t true p=value 7 := h.balancedH
  have hT : winMass t false p=value 7 := h.balancedT
  cases b
  · exact le_min (hH.ge.trans hm) (hp.trans hT).ge
  exact le_min (hp.trans hH).ge (hT.ge.trans hm)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.SquareEdges
