import EqualSetup
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Equal
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {t : Tab} {r : Triangle} {b : Bool}
  {x s h q y l m n d j z a v w : ℝ}

variable {g k : ℝ}

lemma J_eq (x s : ℝ) : J x x s=cash x s := by
  unfold J dark span off cash;ring

lemma rebase (he : h=(g+k)/2) (x s : ℝ) :
    OneHigh.massD x x s g k=x*den x s h ∧ TwoHigh.front x x s=x*num x s ∧
    TwoHigh.gain x x s=x*gain x s := by
  rw [he,TwoHigh.gain,J_eq]
  unfold OneHigh.massD TwoHigh.front TwoHigh.meanNum theta den gain num pre
  constructor
  · ring
  constructor <;> ring

lemma assemble (H : OneHigh.State r t p b x x s g k) (hs : s<1) :
    ∃ h q a d j m n l, Test x s h q a d j m n l := by
  obtain ⟨m,n,M,h1,h2⟩ := H.model
  let B := back t p b r.teamᶜ
  let a := (u r t p b (!b)+Channel.v r t p b (!b))/(2*B)
  let h := (g+k)/2
  let j := jointPay r t p b b/B
  let d := jointPay r t p b (!b)/B
  have hb : 0<B := H.base.bpos
  have ha : u r t p b (!b)+Channel.v r t p b (!b)=2*a*B := by
    unfold a;field_simp
  have hh : u r t p b b+Channel.v r t p b b=2*h*B := by
    rw [H.ha,H.hb]
    unfold h B;ring
  have hd : jointPay r t p b (!b)=d*B := (div_mul_cancel₀ _ hb.ne').symm
  have hj : jointPay r t p b b=j*B := (div_mul_cancel₀ _ hb.ne').symm
  have hx := M.h0.hx
  obtain ⟨q,hq,hr,hv⟩ := ratio_make H (show h=(g+k)/2 by rfl) hs ha
  have ht := H.base.apos.trans H.above
  have P : Moments r t p b h q a d j m n :=
    ⟨H.adm,ht,hb,hr,hq.1.le,ha,hh,hd,hj,h1,h2⟩
  obtain ⟨ha0,ha1⟩ := lower_sum H ha
  have hn : 0<norm x := mul_pos (by norm_num) (sub_pos.mpr hx.2)
  have hC : Hull x s h q := by
    refine ⟨hx,⟨M.large,hs⟩,?_,hq,?_,?_⟩
    · unfold h
      constructor
      · linarith only [M.lo,M.lo']
      linarith only [M.hi,M.hi']
    · rw [hv];exact mul_nonneg ha0 hn.le
    rw [hv];exact mul_lt_mul_of_pos_right ha1 hn
  have hw : value 7=cash x s*B := by rw [←J_eq];exact H.base.back
  have h3 := P.large hC H.base.front hw (link H rfl) ⟨H.base.apos,H.above⟩
  refine ⟨h,q,a,d,j,m,n,_,hC,ha0,hv,div_nonneg (raw_low r H.adm p b).2 hb.le,
    P.small H.base,h3,M.hl,M.hm,M.hn,?_,?_,?_,P.budget⟩
  · apply mul_left_cancel₀ hx.1.ne'
    have hh' := M.hv
    rw [(rebase (show h=(g+k)/2 by rfl) x s).1,(rebase (show h=(g+k)/2 by rfl) x s).2.1] at hh'
    linarith only [hh']
  · rw [←J_eq];exact M.hw
  have hh' := M.obstruction
  rw [(rebase (show h=(g+k)/2 by rfl) x s).1,(rebase (show h=(g+k)/2 by rfl) x s).2.2] at hh'
  apply lt_of_mul_lt_mul_left _ hx.1.le
  linarith only [hh']

theorem common (H : Live p t r b) (ht : Least p t (value 7) w)
    (hp : prob (p r.d) b=prob (p r.f) b) (hj : j∈Set.Ioo (0:ℝ) 1) (he : rootEq j) :
    value 7 ≤ headScore 2 j (pairBias j) := by
  by_contra! hn
  obtain ⟨s,g,k,hs⟩ := OneHigh.State.build H ht hp.le
  obtain ⟨_,eh⟩ := hs.entry
  have h1 := (H.interval ht hj he hn hs.base eh hp.le).2
  rw [←hp] at hs
  obtain ⟨_,_,_,_,_,_,_,_,hc⟩ := assemble hs h1
  exact hn.not_ge (hc.exact hj he)

theorem strict_order (H : Live p t r b) (ht : Least p t (value 7) w)
    (hp : prob (p r.d) b≤prob (p r.f) b) (hj : j∈Set.Ioo (0:ℝ) 1) (he : rootEq j)
    (hv : headScore 2 j (pairBias j)<value 7) :
    prob (p r.d) b<prob (p r.f) b ∧ 4≤(ports p r.j).card ∧
      Channel.v r t p b b<back t p b r.teamᶜ :=
  ⟨lt_of_le_of_ne hp (fun heq => hv.not_ge (common H ht heq hj he)),
    OneHigh.forced_large H ht hp hj he hv⟩


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Equal
