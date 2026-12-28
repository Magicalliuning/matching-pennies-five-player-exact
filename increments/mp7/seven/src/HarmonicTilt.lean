import HarmonicCut
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Harmonic
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {t : Tab} {r : Triangle} {b : Bool}
  {x y s h k τ q j l m n : ℝ}

def charge (h k : ℝ) := 1+(1-k)+2*(1-h)/5

lemma bill (S : OneHigh.State r t p b x y s h k) :
    charge h k * back t p b r.teamᶜ ≤
      2*Soft.pay t p (!b) r.teamᶜ (pair (Porch.outside (2/5) (Channel.L r t b b))
        (Soft.rebate 1 (1/2) (Channel.R r t b b))) := by
  let F := Channel.L r t b b
  let G := Channel.R r t b b
  let V := raw t (!b) r.teamᶜ
  have hp (z : Roll) : V z+(V z-G z*V z)+2*(V z-F z*V z)/5 ≤
      2*(pair (Porch.outside (2/5) F) (Soft.rebate 1 (1/2) G) z * V z) := by
    have H := mode r S.adm b b
    have hf : F z≤1 := (H.gx.range z).2
    have hg : G z≤1 := (H.gy.range z).2
    have hv : 0 ≤ V z := raw_nn _ _ _ _
    unfold pair Porch.outside Soft.rebate
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr hg)) hv]
  have hu := avg_mono p hp
  simp only [div_eq_mul_inv,avg_add,avg_sub,avg_left,avg_right] at hu
  have hh : avg p (fun z => F z*V z)=h*avg p V := S.ha
  have hk : avg p (fun z => G z*V z)=k*avg p V := S.hb
  rw [hh,hk] at hu
  change charge h k*avg p V ≤ 2*avg p (fun z =>
    pair (Porch.outside (2/5) F) (Soft.rebate 1 (1/2) G) z * V z)
  unfold charge
  linarith only [hu]

def posCost (m n : ℝ) := (1-(1-m)/2)*(1-89*(1-n)/100)
def negCost (m n : ℝ) := (1+12*(1-m)/25)*(1+(1-n))

lemma tilted (S : OneHigh.State r t p b x y s h k)
    (hk : 19/20≤k) :
    ∃ m n l : ℝ, m ∈ Set.Icc h 1 ∧ n ∈ Set.Icc k 1 ∧ l ∈ Set.Icc (0:ℝ) 1 ∧
      a r t p b b ≤ posCost m n*l^2 ∧
      charge h k * back t p b r.teamᶜ ≤ negCost m n*(1-l)^2 := by
  let F := Channel.L r t b b
  let G := Channel.R r t b b
  let m := avg p F
  let n := avg p G
  have H := mode r S.adm b b
  have hm : m ∈ Set.Icc (0:ℝ) 1 := Soft.avg_unit p (binary_unit H.gx.1)
  have hn : n ∈ Set.Icc (0:ℝ) 1 := Soft.avg_unit p (binary_unit H.gy.1)
  have hm' : h≤m := by
    apply le_of_mul_le_mul_right _ S.base.bpos
    rw [←S.ha]
    exact negative H.gx (raw_falls S.adm _ _) _
  have hn' : k≤n := by
    apply le_of_mul_le_mul_right _ S.base.bpos
    rw [←S.hb]
    exact negative H.gy (raw_falls S.adm _ _) _
  have hc : (1/2:ℝ)∈Set.Icc (0:ℝ) (1/2) := by norm_num
  let P := Petal.shift p b (1/2) hc
  have hf := Porch.sparse_of (X:=F) (by simp [Triangle.team]) (by simp [Triangle.team]) r.ij H.left
  have hg : Uses (star r.j) G := H.right.weaken (fun d hd => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp hd).2.1⟩)
  have hout : r.j∉r.teamᶜ := by simp [Triangle.team]
  have hfour : r.teamᶜ.card=4 := by rw [Finset.card_compl,r.team_card];rfl
  have hp : Porch.Prices p r.j r.teamᶜ b G hc (Porch.rate (1/2) n) :=
    fun _ h => Porch.primary hc (binary_unit H.gy.1) (h.trans (Petal.neighbors hout)) _ _
  have hu := Porch.tilted_bound S.adm hout hfour hf.1 hf.2 hg (Porch.rate_nn _ _) hp
  rw [Porch.ms_binary (F:=F) p H.gx.1] at hu
  have hu' : Uses (star r.j) (Soft.rebate 1 (1/2) G) := by
    intro z v he
    rw [Soft.rebate,Soft.rebate,hg _ _ he]
  have hv : ∀ U⊆r.teamᶜ, Petal.bill p r.j (!b) U (Soft.rebate 1 (1/2) G)^2 ≤
      comparison P r.j (!b) U * (1-1/2*n)^2 :=
    fun _ ht => Petal.dim_fee hc (binary_unit H.gy.1) p b (ht.trans (Petal.neighbors hout))
  have hv' := Porch.tilted_bound S.adm hout hfour (Porch.outside_uses hf.1 (2/5))
    (Porch.outside_uses hf.2 (2/5)) hu' (Petal.cp hc hn.2).le hv
  have hs := Soft.level_both t p P b hout hfour
  rw [hs,Porch.ms_out (F:=F) p H.gx.1] at hv'
  let l := Soft.level t p P b r.teamᶜ r.j
  refine ⟨m,n,l,⟨hm',hm.2⟩,⟨hn',hn.2⟩,
    ⟨Soft.level_nn _ _ _ _ _ _,sub_nonneg.mp (hs ▸ Soft.level_nn _ _ _ _ _ _)⟩,?_,?_⟩
  · have hm0 : Real.sqrt m≤1-(1-m)/2 := by
      linarith only [sq_nonneg (1-Real.sqrt m),Real.sq_sqrt hm.1]
    have hn0 : Porch.rate (1/2) n ≤ 1-89*(1-n)/100 := by
      linarith only [Porch.rate_near (show n∈Set.Icc (9409/10000:ℝ) 1 from
        ⟨by linarith only [hk,hn'],hn.2⟩)]
    exact hu.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hm0 hn0 (Porch.rate_nn _ _) ((Real.sqrt_nonneg m).trans hm0)) (sq_nonneg _))
  have hm0 : Porch.load (2/5) m≤1+12*(1-m)/25 := by linarith only [Porch.load_near hm]
  refine (bill S).trans ((mul_le_mul_of_nonneg_left hv' (by norm_num : (0:ℝ)≤2)).trans ?_)
  change 2*(Porch.load (2/5) m*(1-1/2*n)*(1-l)^2)≤_
  unfold negCost
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm0
    (Petal.cp hc hn.2).le) (sq_nonneg (1-l))]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Harmonic
