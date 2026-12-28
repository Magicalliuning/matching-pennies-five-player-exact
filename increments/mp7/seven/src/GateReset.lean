import GateRange
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Channel
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo
noncomputable section

variable {p : Bias} {t : Tab} {r : Triangle} {w d x y h s : ℝ} {b c : Bool}
  {F G : Kernel} {S : Team}

def route (r : Triangle) (p : Bias) (l m n : I) :=
  Function.update (Function.update (Function.update p r.d l) r.f m) r.e n

lemma same_mean {g : Kernel} (hf : Independent r g) (p : Bias) (l m n : I) :
    avg (route r p l m n) g=avg p g := by
  rw [route,(hf _ r.in_team.2.1).change,(hf _ r.in_team.2.2).change,
    (hf _ r.in_team.1).change]

lemma Live.install (h : Live p t r b) {z : ℝ}
    (hx : x∈Set.Ioo (0:ℝ) 1) (hy : y∈Set.Ioo (0:ℝ) 1) (hz : z∈Set.Ioo (0:ℝ) 1) :
    ∃ l m n, live (route r p l m n)=live p ∧
      prob (route r p l m n r.d) b=x ∧ prob (route r p l m n r.f) b=y ∧
      prob (route r p l m n r.e) b=z := by
  obtain ⟨l,hl,hl'⟩ := vary_bias b hx
  obtain ⟨m,hm,hm'⟩ := vary_bias b hy
  obtain ⟨n,hn,hn'⟩ := vary_bias b hz
  have he := keep_live h.ld hl'
  have hf := (keep_live (a:=r.f) (p:=Function.update p r.d l)
    (by rw [he];exact h.lf) hm').trans he
  refine ⟨l,m,n,(keep_live (a:=r.e) (by rw [hf];exact h.flex.1) hn').trans hf,?_,?_,?_⟩
  · simpa [route,r.distinct.1,r.distinct.2.2.symm] using hl
  · simpa [route,r.distinct.2.1.symm] using hm
  simpa [route] using hn

lemma raw_fit (r : Triangle) (t : Tab) (b c : Bool) :
    raw (Porch.fit r t b) c r.teamᶜ=raw t c r.teamᶜ := by
  funext z
  apply Finset.prod_congr rfl
  intro i hi
  have hn := Finset.mem_compl.mp hi
  have hk : i≠r.k := fun he => hn (by rw [he];simp [Triangle.team])
  simp [Porch.fit,output,hk,hn]

lemma forced_fit (r : Triangle) (ht : Admissible t) (b : Bool) (q : Bias)
    (z : Roll) (hz : Wins (Porch.fit r t b) q b z) :
    z r.d=b ∧ z r.e=b ∧ z r.f=b := by
  obtain ⟨hi,_,hk⟩ := (Porch.framing r ht b).rows z
  have hh := Porch.fit_ok r ht b
  rw [hz.person_one hh] at hi hk
  by_cases hd : z r.d=b
  · by_cases hf : z r.f=b
    · refine ⟨hd,?_,hf⟩
      by_contra he
      simp [lamp,he] at hi
    simp [lamp,hf] at hk
  simp [lamp,hd] at hk

lemma Live.full (h : Live p t r b) (ht : Admissible t) {q : Bias} (he : live q=live p) :
    Porch.Full r b q (Porch.fit r t b) := by
  refine ⟨?_,by rw [he];exact h.ld,by rw [he];exact h.flex.1,by rw [he];exact h.lf,
    fun z hz => (forced_fit r ht b q z hz).1,fun z hz => (forced_fit r ht b q z hz).2.1,
    fun z hz => (forced_fit r ht b q z hz).2.2⟩
  intro i hi
  apply h.tip i
  unfold Link at *
  rwa [←he]

lemma optimal_change (h : Least p t (value 7) w) {q : Bias} {u : Tab}
    (hu : Admissible u) (he : live q=live p)
    (hh : value 7 ≤ winMass u b q) (hk : value 7 ≤ winMass u (!b) q) :
    ∃ v, Least q u (value 7) v := by
  have hv : value 7 ≤ min (avg q (Seven.plus u)) (avg q (Seven.minus u)) := by
    cases b
    · exact le_min hk hh
    exact le_min hh hk
  have hmin (d) (hd : d ∈ live q) (c : Bool) :
      min (avg (pin q d c) (Seven.plus u)) (avg (pin q d c) (Seven.minus u)) < value 7 :=
    h.minimal _ (by rw [←he];exact pin_live hd c) _ hu
  obtain ⟨hh',ht',z,hz,ha⟩ := active_weight q (Seven.plus u) (Seven.minus u) (value 7)
    (fun p' => (value_attained 7).2 ⟨(p',u),rfl⟩) hv (by rw [he];exact h.has_axis) hmin
  exact ⟨z,hu,hh',ht',hz,ha,fun _ hl => h.minimal _ (by rwa [←he])⟩


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Channel
