import HalfLeg

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Half
open Cubes Cubes.Law
noncomputable section

def plane (x z : Law) :=
  let w := z*z
  let N := 8*w+1+z-8*x
  (16-9*z)*w*w*((x-w)*8*w+N)-10*x*x*(1-w)*N*N

def area : Region := ⟨⟨269,500,1000⟩,⟨569,720,1000⟩,⟨0,1,1⟩⟩
def verify (B : Region) (_ : Bool) := Law.test 540 B (plane left middle)
def mesh : Channel.Grid Bool :=
  (.split .prob (.split .arm (.split .prob (.leaf true) (.leaf true)) (.leaf true))
    (.split .arm (.leaf true) (.split .prob (.split .arm (.leaf true) (.leaf true)) (.leaf true))))

set_option maxHeartbeats 3500000 in
theorem verified : Channel.runGrid verify area mesh=true := by decide +kernel

lemma grid {x z Y : ℝ} (hx : x∈Set.Icc (27/100:ℝ) (1/2))
    (hz : z∈Set.Icc (57/100:ℝ) (72/100)) (he : z^2*Y=z^2+(1+z)/8-x) :
    40*x^2*(1-z^2)*Y^2 ≤ (8-9/2*z)*z^2*(x+Y-z^2) := by
  have hn : Law.on area ⟨x,z,1⟩ := by
    norm_num [Law.on,area,Petal.Segment.inside]
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [hx.1,hx.2,hz.1,hz.2]
  obtain ⟨B,b,hb,hc⟩ := Channel.cover hn verified
  have h := Law.nonneg hb hc
  simp only [plane,Law.minus,Law.eval,Nat.cast_one,Nat.cast_ofNat] at h
  have hr : 8*(z*z)+1+z-8*x = 8*(z^2*Y) := by linarith only [he]
  rw [hr] at h
  apply le_of_mul_le_mul_left _ (pow_pos (by linarith only [hz.1] : 0<z) 4)
  linarith only [h]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Half
