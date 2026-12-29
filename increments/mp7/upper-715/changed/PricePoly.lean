import TightNumbers
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wide
open Four Wedge
noncomputable section

def overCost (p m : ℝ) := 4*(1-p)*(p^2+(1-p^2)*(1-m)^2)
def budget (p m : ℝ) := 13/8*p-overCost p m-5/8*p*Phi p m

variable {p m : ℝ}
open Cubes Cubes.Law
def formula (p m : Law) (b : Bool) :=
  let Z := 16*(1-p)^2*m^2*((1-m)^2+p^2*m*(2-m))
  if b then 13*p-8*(4*(1-p)*(p^2+(1-p^2)*(1-m)^2))-5*p*Z
  else 143-200*Z
def priceBox : Region := ⟨⟨289,500,1000⟩,⟨729,1000,1000⟩,⟨0,1,1⟩⟩
def testPrice (B : Region) (b : Bool) := Law.test 480 B (formula left middle b)
def priceTree : Channel.Grid Bool := (.split .arm (.split .prob (.split .arm (.leaf false) (.leaf true)) (.split .arm (.split .arm (.leaf false) (.split .arm (.leaf false) (.split .prob (.split .prob (.split .arm (.leaf false) (.split .arm (.split .prob (.leaf false) (.split .prob (.leaf false) (.split .prob (.split .arm (.leaf false) (.leaf true)) (.leaf true)))) (.leaf true))) (.split .arm (.split .arm (.leaf false) (.split .arm (.leaf false) (.split .prob (.split .prob (.leaf false) (.split .prob (.split .arm (.leaf false) (.leaf true)) (.leaf true))) (.leaf true)))) (.leaf true))) (.leaf true)))) (.leaf true))) (.leaf true))

set_option maxHeartbeats 4500000 in
theorem price_valid : Channel.runGrid testPrice priceBox priceTree=true := by decide +kernel

lemma price_region (hp : p ∈ Set.Icc (29/100:ℝ) (1/2))
    (hm : m ∈ Set.Icc (73/100:ℝ) 1) (hh : bar < Phi p m) : 0 ≤ budget p m := by
  have hn : Law.on priceBox ⟨p,m,1⟩ := by
    norm_num [Law.on,priceBox,Petal.Segment.inside]
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [hp.1,hp.2,hm.1,hm.2]
  obtain ⟨B,b,hb,hc⟩ := Channel.cover hn price_valid
  have he := Law.nonneg hb hc
  cases b <;> simp only [formula,Law.minus,Law.power,Law.eval,Nat.cast_one,Nat.cast_ofNat,
    Bool.false_eq_true,↓reduceIte] at he
  · unfold bar Phi at hh
    linarith only [he,hh]
  unfold budget overCost Phi
  linarith only [he]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wide
