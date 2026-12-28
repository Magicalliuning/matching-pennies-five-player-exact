import SoloCover
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Solo
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section

variable {k L u v t m n a b x y h : ℝ} {hard : Bool}

structure Choice (k L t u : ℝ) (hard : Bool) : Prop where
  kt : k ∈ Set.Ioc (0:ℝ) 8
  lt : L ∈ Set.Ioc (0:ℝ) 1
  ut : u ∈ Set.Ioo (0:ℝ) 1
  tt : t ∈ Set.Ioo (0:ℝ) 1
  le : u ≤ t
  base : L=rim t u
  mode : hard=true → 5*k*u ≤ 4*k-8
  data : Figures k L t u hard

lemma Choice.u_pos (hc : Choice k L t u hard) : 0 < rat k L u :=
  div_pos (mul_pos hc.kt.1 hc.lt.1) (mul_pos (by norm_num) hc.ut.1)

lemma Choice.t_pos (hc : Choice k L t u hard) : 0 < rat k L t :=
  div_pos (mul_pos hc.kt.1 hc.lt.1) (mul_pos (by norm_num) hc.tt.1)

lemma Choice.legal (hc : Choice k L t u hard)
    (hm : m ∈ Set.Icc (1-u^2/L) 1) (hn : n ∈ Set.Icc (1-t^2/L) 1) :
    Legal (rat k L u) (rat k L t) (1-m) (1-n) := by
  have h1 : 1-m ≤ u^2/L := by linarith only [hm.1]
  have h2 : 1-n ≤ t^2/L := by linarith only [hn.1]
  have ha := rat_side hc.kt hc.lt hc.ut.1
  have hb := rat_side hc.kt hc.lt hc.tt.1
  have h3 := hc.data.corr
  unfold scoreGate at h3
  refine ⟨hc.u_pos.le,hc.t_pos.le,rat_order hc.kt.1 hc.lt.1 hc.ut.1 hc.le,
    (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans ha,
    (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans hb,?_⟩
  exact corner_reduce (sub_nonneg.mpr hm.2) h1 (sub_nonneg.mpr hn.2) h2 ha hb
    (rat_corner hc.lt.1 hc.ut.1 hc.tt.1 (sub_nonneg.mp h3) hc.base)

lemma Choice.mass (hc : Choice k L t u hard) (hm : m ∈ Set.Icc (0:ℝ) 1)
    (hm' : 1-u^2/L ≤ m) :
    power (rat k L u) m ≤ hiNum k L u hard / hiDen k L u hard := by
  cases hard
  · exact (crest_bound hc.u_pos hm).trans_eq (crest_soft hc.kt.1 hc.lt.1 hc.ut.1)
  · have hv : 2*u-u^2 ≤ L := by
      rw [hc.base]
      unfold rim
      linarith only [mul_nonneg (sub_nonneg.mpr hc.le) (sub_nonneg.mpr hc.ut.2.le)]
    exact (past_peak hc.u_pos hm hm'
      (peak_test hc.kt.1 hc.lt.1 hc.ut.1 hv (hc.mode rfl))).trans_eq (stiff_eq k hc.lt.1 hc.ut.1)

lemma powers_nn (hm : 0 ≤ m) (a : ℝ) : 0 ≤ power a m :=
  mul_nonneg hm (sq_nonneg _)

lemma square_first (ha : 0<a) (hb : 0<b)
    (hm : m ∈ Set.Icc (0:ℝ) 1) (hn : n ∈ Set.Icc (0:ℝ) 1)
    (he : (1024:ℝ)*(1-L)^2*L^2*((1+a)*(1+b)) ≤ Petal.target^2*729*a*b) :
    (8*(1-L)*L)^2*(power a m*power b n) ≤ (Petal.target*((1+a)*(1+b)))^2 := by
  have hu := mul_le_mul (crest_bound ha hm) (crest_bound hb hn) (powers_nn hn.1 _)
    ((powers_nn hm.1 _).trans (crest_bound ha hm))
  refine le_trans (mul_le_mul_of_nonneg_left hu (sq_nonneg _)) ?_
  unfold crest
  field_simp
  linarith only [he]

lemma first_raw (hc : Choice k L t u hard) :
    1024*(1-L)^2*L^2*((1+rat k L u)*(1+rat k L t)) ≤
      Petal.target^2*729*rat k L u*rat k L t := by
  apply le_of_mul_le_mul_right _ (show 0 < 64*u*t from
    mul_pos (mul_pos (by norm_num) hc.ut.1) hc.tt.1)
  have hu := hc.ut.1
  have ht := hc.tt.1
  have he := hc.data.head
  unfold firstGate mark at he
  unfold rat Petal.target
  field_simp
  linarith only [mul_nonneg he (sq_nonneg L)]

lemma last_raw (hc : Choice k L t u hard) (hm : m ∈ Set.Icc (0:ℝ) 1)
    (hn : n ∈ Set.Icc (0:ℝ) 1) (hm' : 1-u^2/L ≤ m) :
    (8*(1-L)*finalJ L t u)^2*(power (rat k L u) m*power (rat k L t) n) ≤
      (Petal.target*endval k L)^2 := by
  have h1 := hc.mass hm hm'
  have h2 := (crest_bound hc.t_pos hn).trans_eq (crest_soft hc.kt.1 hc.lt.1 hc.tt.1)
  have hu := mul_le_mul h1 h2 (powers_nn hn.1 _) ((powers_nn hm.1 _).trans h1)
  apply le_trans (mul_le_mul_of_nonneg_left hu (sq_nonneg _))
  have ht := hc.tt.1
  have hk := hc.kt.1
  have hl := hc.lt.1
  have hv := hc.ut.1
  have hd : 0 < hiDen k L u hard := by unfold hiDen;split <;> positivity
  unfold soft
  rw [div_mul_div_comm,←mul_div_assoc,div_le_iff₀ (by positivity)]
  have hh := hc.data.back
  unfold lastGate at hh
  unfold Petal.target endval
  linarith only [hh]

lemma Choice.priced (hc : Choice k L t u hard) (hx : x=1-t) (hy : y=1-u)
    (hx0 : 0<x) (hy0 : 0<y) :
    promise x y (rat k L u) (rat k L t) (x*y)=endval k L := by
  have hl := hc.lt.1
  have ht := hc.tt.1
  have hu := hc.ut.1
  have he : span x y=L := by rw [hc.base,hx,hy];unfold rim span;ring
  have h1 : promise x y (rat k L u) (rat k L t) (x*y) =
      1+rat k L u*u+rat k L t*t+rat k L u*rat k L t*(t*u/L) := by
    unfold promise cost
    rw [he]
    field_simp
    rw [hx,hy,hc.base]
    unfold rim off
    ring
  rw [h1];unfold rat endval
  field_simp
  ring

lemma Choice.dark_eq (hc : Choice k L t u hard) (hx : x=1-t) (hy : y=1-u) :
    dark x y (x*y)=finalJ L t u := by
  rw [hx,hy,hc.base]
  unfold finalJ rim dark span off;ring

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Solo
