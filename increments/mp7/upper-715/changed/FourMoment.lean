import PriceBound
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section

lemma four_step {x y a b c d e f g h p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h)
    (hx : x^2 ≤ a*b*c*d) (hy : y^2 ≤ e*f*g*h) (h1 : q+p=1)
    (h2 : a=e ∨ b=f ∨ c=g) (h3 : a=e ∨ b=f ∨ d=h)
    (h4 : a=e ∨ c=g ∨ d=h) (h5 : b=f ∨ c=g ∨ d=h) :
    (q*x+p*y)^2 ≤ (q*a+p*e)*(q*b+p*f)*(q*c+p*g)*(q*d+p*h) := by
  rcases h2 with rfl|rfl|rfl
  · rw [←add_mul q p a,h1,one_mul]
    have hl : a*b=a*f ∨ c=g ∨ d=h := h5.imp (by intro hu;rw [hu]) id
    convert sq_step hp hq (mul_nonneg ha hb) hc hd (mul_nonneg ha hf) hg hh hx hy h1 hl using 1
    ring
  · rw [←add_mul q p b,h1,one_mul]
    have hl : a*b=e*b ∨ c=g ∨ d=h := h4.imp (by intro hu;rw [hu]) id
    convert sq_step hp hq (mul_nonneg ha hb) hc hd (mul_nonneg he hb) hg hh hx hy h1 hl using 1
    ring
  · rw [←add_mul q p c,h1,one_mul]
    rw [mul_right_comm a b c] at hx
    rw [mul_right_comm e f c] at hy
    have hl : a*c=e*c ∨ b=f ∨ d=h := h3.imp (by intro hu;rw [hu]) id
    convert sq_step hp hq (mul_nonneg ha hc) hb hd (mul_nonneg he hc) hf hh hx hy h1 hl using 1
    ring

theorem fourth_sq {f g h k : Kernel} (ha : ReadTwo f g h) (hb : ReadTwo f g k)
    (hc : ReadTwo f h k) (hd : ReadTwo g h k) (p : Bias) :
    (avg p (fun z => f z*g z*h z*k z))^2 ≤ ms p f*ms p g*ms p h*ms p k := by
  by_cases hz : live p = ∅
  · obtain ⟨z,he⟩ := pure_law hz
    simp only [ms,he,mul_pow,le_refl]
  obtain ⟨d,hd'⟩ := Finset.nonempty_iff_ne_empty.mpr hz
  have h1 := fourth_sq ha hb hc hd (pin p d false)
  have h2 := fourth_sq ha hb hc hd (pin p d true)
  have eq {F : Kernel} (hh : Ignores F d) :
      ms (pin p d false) F = ms (pin p d true) F := (hh.ms_eq false p).trans (hh.ms_eq true p).symm
  rw [avg_split p d,ms_split p f d,ms_split p g d,ms_split p h d,ms_split p k d]
  exact four_step (mem_live.mp hd').1 (sub_pos.mpr (mem_live.mp hd').2)
    (ms_nn _ _) (ms_nn _ _) (ms_nn _ _) (ms_nn _ _) (ms_nn _ _) (ms_nn _ _) (ms_nn _ _) (ms_nn _ _)
    h1 h2 (by ring) ((ha d).imp eq (Or.imp eq eq)) ((hb d).imp eq (Or.imp eq eq))
    ((hc d).imp eq (Or.imp eq eq)) ((hd d).imp eq (Or.imp eq eq))
termination_by (live p).card
decreasing_by all_goals exact pin_live hd' _

lemma three_away_square (t : Tab) (p : Bias) (s : ThreeAway) (b : Bool) :
    winMass t b p ^ 2 ≤ colSq t p s.first b * colSq t p s.second b * colSq t p s.third b *
      ms p (raw t b s.last) := by
  rw [three_away_payoff]
  exact fourth_sq
    (dep_groups s.fg s.fl s.gl (block_sees _ _ _ _) (block_sees _ _ _ _) (block_sees _ _ _ _))
    (dep_groups s.fg s.fr s.gr (block_sees _ _ _ _) (block_sees _ _ _ _) (raw_sees _ _ _))
    (dep_groups s.fl s.fr s.lr (block_sees _ _ _ _) (block_sees _ _ _ _) (raw_sees _ _ _))
    (dep_groups s.gl s.gr s.lr (block_sees _ _ _ _) (block_sees _ _ _ _) (raw_sees _ _ _)) p

lemma ms_raw_sum (t : Tab) (p : Bias) {G : Team} (hne : G.Nonempty) :
    ms p (raw t true G) * ms p (raw t false G) ≤ 1/4 := by
  have hx : ms p (raw t true G) + ms p (raw t false G) ≤ 1 := by
    unfold ms
    rw [←avg_add,←avg_one p]
    apply avg_mono
    intro z
    have hu := raw_sum t hne z
    have ha := raw_nn t true G z
    have hb := raw_nn t false G z
    linarith only [pow_le_pow_left₀ (add_nonneg ha hb) hu 2,mul_nonneg ha hb]
  linarith only [pow_le_pow_left₀ (add_nonneg (ms_nn _ _) (ms_nn _ _)) hx 2,
    sq_nonneg (ms p (raw t true G)-ms p (raw t false G))]

lemma dfactor_nn (t : Tab) (p : Bias) (F : Team) : 0 ≤ dfactor t p F :=
  mul_nonneg (by norm_num) (loss_nn _ _ _)

theorem triple_d (t : Tab) (p : Bias) (s : ThreeAway) (hn : s.last.Nonempty) :
    (productScore p t)^2 ≤ dfactor t p s.first * dfactor t p s.second * dfactor t p s.third := by
  have hh := three_away_square t p s true
  have ht := three_away_square t p s false
  have he := mul_le_mul hh ht (sq_nonneg _) ((sq_nonneg _).trans hh)
  have hu := mul_le_mul_of_nonneg_left (ms_raw_sum t p hn)
    (mul_nonneg (mul_nonneg (loss_nn t p s.first) (loss_nn t p s.second)) (loss_nn t p s.third))
  change (128*(winMass t true p*winMass t false p))^2 ≤ _
  unfold dfactor
  unfold lossSq at hu ⊢
  linarith only [hu,he]

theorem Rising.no_three {p : Bias} {t : Tab} (h : Rising p t) (ht : Admissible t)
    (hs : ThreeDuo p t) : False := by
  obtain ⟨s,hn,hf,hg,hl⟩ := hs
  obtain ⟨x,hx,h1⟩ := hf.price_bound ht
  obtain ⟨y,hy,h2⟩ := hg.price_bound ht
  obtain ⟨z,hz,h3⟩ := hl.price_bound ht
  have hd := cube_amgm (dfactor_nn t p s.first) (dfactor_nn t p s.second)
    (dfactor_nn t p s.third) (s:=1599/2000)
    (le_trans (by norm_num : (1599/2000:ℝ)^3 ≤ (143/200)^2)
      ((pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 143/200)
        (show 143/200 ≤ productScore p t from le_of_lt h) 2).trans (triple_d t p s hn)))
  have hv := away_product s t p hn hx hy hz
  have hw := cube_amgm (wgt_nn t p s.first hx) (wgt_nn t p s.second hy)
    (wgt_nn t p s.third hz) (s:=1126/1000) (le_trans (by unfold Rising productScore at h;linarith only [h] :
      (1126/1000:ℝ)^3 ≤ 256*(headPoly p t*tailPoly p t)) hv)
  linarith only [hd,hw,h1,h2,h3]

theorem Rising.two {p : Bias} {t : Tab} (h : Rising p t) (ht : Admissible t) : TwoDuo p t :=
  (h.shape ht).resolve_right (h.no_three ht)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
