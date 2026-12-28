import PorchSetup
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Porch
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo
noncomputable section

variable {p : Bias} {t : Tab} {b : Bool} {i : Player} {S U : Team} {F G : Kernel}
  {s x y m n c a v : ℝ}

def outside (a : ℝ) (F : Kernel) : Kernel := fun z => 1+a*(1-F z)

lemma ms_binary (p : Bias) (h : ∀ z, F z=0 ∨ F z=1) : ms p F=avg p F := by
  unfold ms
  apply congrArg (avg p)
  funext z
  rcases h z with he|he <;> rw [he] <;> norm_num

lemma ms_out (p : Bias) (h : ∀ z, F z=0 ∨ F z=1) (a : ℝ) :
    ms p (outside a F)=1+(2*a+a^2)*(1-avg p F) := by
  have he (z) : outside a F z ^2=1+(2*a+a^2)*(1-F z) := by
    unfold outside
    rcases h z with e|e <;> rw [e] <;> ring
  rw [ms,funext he,avg_add,avg_one,avg_left,avg_compl]

lemma outside_uses {T : Batch} (hf : Uses T F) (a : ℝ) : Uses T (outside a F) := by
  intro z v h
  rw [outside,outside,hf _ _ h]

lemma shadow_pay (H : Setup p t i S b F G s x y) (ha : 0≤a) (hc : 0≤c) :
    guard s x y a c * back t p b S ≤ Soft.pay t p (!b) S
      (pair (outside a F) (Soft.rebate 1 c G)) := by
  let Z := raw t (!b) S
  have hv (u) :
      pair (outside a F) (Soft.rebate 1 c G) u * Z u =
        (1+a)*Z u - a*(F u*Z u) - c*(1+a)*(G u*Z u) + a*c*(pair F G u*Z u) := by
    unfold pair outside Soft.rebate;ring
  have he : Soft.pay t p (!b) S (pair (outside a F) (Soft.rebate 1 c G)) =
      (1+a)*back t p b S - a*crossPay t p b S F -
      c*(1+a)*crossPay t p b S G + a*c*crossPay t p b S (pair F G) := by
    change avg p (fun z => pair (outside a F) (Soft.rebate 1 c G) z*Z z)=_
    rw [funext hv,avg_add,avg_sub,avg_sub,avg_left,avg_left,avg_left,avg_left]
    rfl
  rw [he,H.first,H.second,guard,add_mul,div_mul_eq_mul_div]
  apply le_of_mul_le_mul_left _ H.range.wpos
  rw [mul_add,mul_div_cancel₀ _ H.range.wpos.ne']
  have hp := mul_le_mul_of_nonneg_left H.total (mul_nonneg ha hc)
  unfold W at hp ⊢
  linarith only [hp]

lemma Setup.jpos (H : Setup p t i S b F G s x y) : 0 < J s x y :=
  pos_of_mul_pos_left ((lt_trans (by norm_num [Vlo]) lower_numeric).trans_eq H.dull) H.pos.le

lemma Setup.gain_pos (H : Setup p t i S b F G s x y) : 0 < gain s x y :=
  mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos H.range.hs.1 _)) H.range.hx.1)
    H.range.hy.1) H.jpos

def Prices (p : Bias) (i : Player) (S : Team) (b : Bool) (G : Kernel)
    (hc : c∈Set.Icc (0:ℝ) (1/2)) (v : ℝ) :=
  ∀ U⊆S, Petal.bill p i b U G^2 ≤ comparison (Petal.shift p b c hc) i b U*v^2

lemma Setup.offer (H : Setup p t i S b F G s x y) (hc : c∈Set.Icc (0:ℝ) (1/2)) :
    Prices p i S b G hc (rate c (avg p G)) :=
  fun _ h => primary hc (binary_unit H.gb) (h.trans (Petal.neighbors H.out)) _ _

lemma Setup.dual (H : Setup p t i S b F G s x y) (ha : 0≤a)
    (hc : c∈Set.Icc (0:ℝ) (1/2)) (hv : 0≤v) (hp : Prices p i S b G hc v) :
    ∃ l ∈ Set.Icc (0:ℝ) 1,
      head t p b S F G ≤ Real.sqrt (avg p F)*v*l^2 ∧
      guard s x y a c*back t p b S ≤ load a (avg p F)*(1-c*avg p G)*(1-l)^2 := by
  let q := Petal.shift p b c hc
  have hg := binary_unit H.gb
  have hn := Soft.avg_unit p hg
  have h0 : Uses (star i) (Soft.rebate 1 c G) := by
    intro z w he
    rw [Soft.rebate,Soft.rebate,H.snd _ _ he]
  have h1 := tilted_bound H.adm H.out H.four H.fst H.blind H.snd hv hp
  rw [ms_binary p H.fb] at h1
  have hh : ∀ U⊆S, Petal.bill p i (!b) U (Soft.rebate 1 c G)^2 ≤
      comparison q i (!b) U * (1-c*avg p G)^2 :=
    fun _ ht => Petal.dim_fee hc hg p b (ht.trans (Petal.neighbors H.out))
  have h2 := (shadow_pay H ha hc.1).trans (tilted_bound H.adm H.out H.four
    (outside_uses H.fst a) (outside_uses H.blind a) h0 (Petal.cp hc hn.2).le hh)
  have h3 := Soft.level_both t p q b H.out H.four
  rw [h3,ms_out p H.fb] at h2
  refine ⟨Soft.level t p q b S i,⟨Soft.level_nn _ _ _ _ _ _,?_⟩,h1,h2⟩
  exact sub_nonneg.mp (h3 ▸ Soft.level_nn _ _ _ _ _ _)

theorem Setup.gap (H : Setup p t i S b F G s x y) (ha : 0≤a)
    (hc : c∈Set.Icc (0:ℝ) (1/2)) (hv : 0≤v) (hp : Prices p i S b G hc v)
    (hr : gain s x y * spent a (avg p F) * (v*(1-c*avg p G)) ≤
      Petal.target * guard s x y a c) : False := by
  obtain ⟨l,hl,h1,h2⟩ := H.dual ha hc hv hp
  have h3 : (l*(1-l))^2 ≤ (1/4:ℝ)^2 := pow_le_pow_left₀
    (mul_nonneg hl.1 (sub_nonneg.mpr hl.2)) (by linarith only [sq_nonneg (2*l-1)]) 2
  have h0 := H.range.guard_pos ha hc
  have h4 := mul_le_mul h1 h2 (mul_nonneg h0.le H.pos.le)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hv) (sq_nonneg _))
  have h5 := mul_le_mul_of_nonneg_left h4 H.gain_pos.le
  have hn := Soft.avg_unit p (binary_unit H.gb)
  have h6 := mul_le_mul_of_nonneg_left h3 (mul_nonneg
    (mul_nonneg H.gain_pos.le (spent_nn a (avg p F))) (mul_nonneg hv (Petal.cp hc hn.2).le))
  have h7 : 128*value 7^2=16*gain s x y*head t p b S F G*back t p b S := by
    rw [sq]
    conv_lhs => arg 2;arg 1;rw [H.bright]
    conv_lhs => arg 2;arg 2;rw [H.dull]
    unfold gain;ring
  have hh := mul_lt_mul_of_pos_right ((lt_trans
    (by norm_num [Petal.target] : Petal.target<6191442904430897288/(10:ℝ)^19))
    necessary_product) h0
  rw [h7] at hh
  unfold spent at h6 hr
  linarith only [hh,h5,h6,hr]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Porch
