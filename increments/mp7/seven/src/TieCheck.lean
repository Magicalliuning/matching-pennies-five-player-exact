import TieCost

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Pool.Ties
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {L M : Line} {v B x : ℝ} {p : Bias} {F G : Kernel}

def Pass (v B : ℝ) (L M : Line) :=
  ∀ x∈points v B L M, x∈Set.Icc (0:ℝ) 1 → Prices v (L.atT x) B (M.atT x)

lemma fixed (hv : 0<v) (hs : Pass v B L M) (hl : L.d=0) (hm : 0≤M.d)
    (hx : x∈Set.Icc (0:ℝ) 1) (ha : 0≤L.atT x)
    (hc : ∀ y∈Set.Icc (0:ℝ) 1, M.atT y∈Set.Icc (0:ℝ) B) :
    Prices v (L.atT x) B (M.atT x) := by
  have he : L.atT x=L.atT 0 := by simp [Line.atT,hl]
  have hh : M.atT 0≤M.atT x := by simp [Line.atT,mul_nonneg hm hx.1]
  have ht := hs 0 (by simp [points]) ⟨le_rfl,zero_le_one⟩
  rw [←he] at ht
  apply (price_iff hv ha (hc x hx)).mpr
  intro s hu z hz
  have hh' := (price_iff hv ha (hc 0 ⟨le_rfl,zero_le_one⟩)).mp ht s hu z hz
  apply le_trans _ hh'
  apply min_le_min le_rfl
  unfold shade
  linarith only [mul_le_mul_of_nonneg_left hh
    (mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hz.2))]

lemma pass_iff (hv : 0<v) (hl : 0≤L.d) (hm : 0≤M.d)
    (ha : ∀ y∈Set.Icc (0:ℝ) 1, 0≤L.atT y)
    (hc : ∀ y∈Set.Icc (0:ℝ) 1, M.atT y∈Set.Icc (0:ℝ) B) :
    Pass v B L M ↔ ∀ y∈Set.Icc (0:ℝ) 1, Prices v (L.atT y) B (M.atT y) := by
  refine ⟨?_,fun h x _ => h x⟩
  intro H y hy
  by_cases hb : v<B
  swap
  · exact fun _ he => (hb he).elim
  rcases hl.eq_or_lt with he|he
  · exact fixed hv H he.symm hm hy (ha y hy) hc
  have get (x : ℝ) (hx : x∈Set.Icc (0:ℝ) 1) (hi : x∈points v B L M) :=
    (split_price hv hb (ha x hx) (hc x hx)).mp (H x hi hx)
  rw [split_price hv hb (ha y hy) (hc y hy)]
  constructor
  · intro ht
    by_contra! hn
    obtain ⟨x,hx,hh,hp,hu⟩ := peak (f:=fun t => q v B (L.atT t) (M.atT t))
      (r:=fun t => L.atT t*M.atT t-v*B) (by unfold q Line.atT;fun_prop)
      (by unfold Line.atT;fun_prop) hy (sub_nonpos.mpr ht) hn
    have hi : x∈points v B L M := by
      rcases hu with h|h|h|h
      · simp [points,h]
      · simp [points,h]
      · simp only [points,Finset.mem_union]
        exact .inl (.inl (.inr (switch_mem he hv hb (sub_eq_zero.mp h))))
      · simp only [points,Finset.mem_union]
        exact .inl (.inr (q_mem he h hp))
    exact hp.not_ge ((get x hx hi).1 (sub_nonpos.mp hh))
  intro ht
  by_contra! hn
  obtain ⟨x,hx,hh,hp,hu⟩ := peak (f:=fun t => r v B (L.atT t) (M.atT t))
    (r:=fun t => v*B-L.atT t*M.atT t) (by unfold r Line.atT;fun_prop)
    (by unfold Line.atT;fun_prop) hy (sub_nonpos.mpr ht) hn
  have hi : x∈points v B L M := by
    rcases hu with h|h|h|h
    · simp [points,h]
    · simp [points,h]
    · simp only [points,Finset.mem_union]
      exact .inl (.inl (.inr (switch_mem he hv hb (sub_eq_zero.mp h).symm)))
    · exact Finset.mem_union_right _ (r_mem he hm hv hb h)
  exact hp.not_ge ((get x hx hi).2 (sub_nonpos.mp hh))

def track (p : Bias) (F G : Kernel) (k : ℝ) (R : Kernel) : Line :=
  let a := good p R (cut F G k 0)
  ⟨a,good p R (cut F G k 1)-a⟩

lemma track_at (p : Bias) (F G : Kernel) (k : ℝ) (R : Kernel) (d : I) :
    (track p F G k R).atT d=good p R (cut F G k d) := by
  have h : good p R (cut F G k d)=
      (1-(d:ℝ))*good p R (cut F G k 0)+(d:ℝ)*good p R (cut F G k 1) := by
    unfold good
    rw [←avg_law]
    apply congrArg (avg p)
    funext x
    unfold cut
    split_ifs <;> simp
    ring
  unfold track Line.atT
  dsimp only
  linarith only [h]

lemma track_inc (p : Bias) (F G : Kernel) (k : ℝ) {R : Kernel} (h : ∀ x, 0≤R x) :
    0≤(track p F G k R).d := by
  apply sub_nonneg.mpr
  apply avg_mono
  intro x
  apply mul_le_mul_of_nonneg_right _ (h x)
  unfold cut
  split_ifs <;> simp

def FiniteTests (p : Bias) (F G : Kernel) (v : ℝ) :=
  ∀ x, 0<F x → let T := track p F G (price F G x)
    Pass v (avg p G) (T F) (T G)

theorem finite_iff (hv : 0<v) (hF : ∀ x, 0≤F x) (hG : ∀ x, 0≤G x) :
    FiniteTests p F G v ↔ Ladder p F G v := by
  unfold FiniteTests Ladder
  apply forall_congr'
  intro x
  apply forall_congr'
  intro _
  let k := price F G x
  have ha (y : ℝ) (hy : y∈Set.Icc (0:ℝ) 1) : 0≤(track p F G k F).atT y := by
    rw [track_at p F G k F (⟨y,hy⟩:I)]
    exact (good_range p _ hF).1
  have hc (y : ℝ) (hy : y∈Set.Icc (0:ℝ) 1) :
      (track p F G k G).atT y∈Set.Icc (0:ℝ) (avg p G) := by
    rw [track_at p F G k G (⟨y,hy⟩:I)]
    exact good_range p _ hG
  dsimp only
  rw [pass_iff hv (track_inc p F G k hF) (track_inc p F G k hG) ha hc]
  constructor
  · intro H d
    have hu := H d d.property
    rwa [track_at,track_at] at hu
  intro H y hy
  rw [track_at p F G k F (⟨y,hy⟩:I),track_at p F G k G (⟨y,hy⟩:I)]
  exact H ⟨y,hy⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Pool.Ties
