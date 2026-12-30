import Hit
import CellAverage

/-! A synchronized replacement of any two live binary inputs would raise
both scores at a least-support maximizer. This replacement need not be a
legal source for all endpoints. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Sync
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section

lemma crossing {H h T t w v : ℝ} (hw : w∈Set.Ioo (0:ℝ) 1) (hu : v<H)
    (hl : h<v) (h1 : v<linear H T w) (h0 : v<linear h t w) :
    ∃ a : I, v < linear H h a ∧ v < linear T t a := by
  have ht : v<t := by
    by_contra! hb
    unfold linear at h0
    linarith only [h0,mul_lt_mul_of_pos_left hl hw.1,
      mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hw.2.le)]
  by_cases ht' : v<T
  · exact ⟨1,by simpa [linear] using hu,by simpa [linear] using ht'⟩
  have hr : 0 < H-T+(t-h) := by linarith only [hu,hl,ht,ht']
  let a : I := ⟨(t-h)/(H-T+(t-h)), div_nonneg (by linarith only [hl,ht]) hr.le,
    (div_le_one hr).mpr (by linarith only [hu,ht'])⟩
  have he : linear H h a=linear T t a := by
    have he' : (a:ℝ)*(H-T+(t-h))=t-h := div_mul_cancel₀ _ hr.ne'
    unfold linear
    linarith only [he']
  have hz : v<linear (linear H T w) (linear h t w) a := by
    rcases a.property.1.eq_or_lt with ho|ho
    · unfold linear
      rw [←ho,zero_mul,zero_add,sub_zero,one_mul]
      exact h0
    change v<(a:ℝ)*linear H T w+(1-(a:ℝ))*linear h t w
    linarith only [mul_lt_mul_of_pos_left h1 ho,
      mul_le_mul_of_nonneg_left h0.le (sub_nonneg.mpr a.property.2)]
  rw [show linear (linear H T w) (linear h t w) a=linear (linear H h a) (linear T t a) w
      by unfold linear;ring,he,show ∀ z : ℝ, linear z z w=z by intro z;unfold linear;ring] at hz
  exact ⟨a,by rwa [he],hz⟩

def join (d e : Axis) (z : Roll) : Roll := Function.update z e (z d)

lemma copy_mix (p : Bias) (d e : Axis) (a : I) (F : Roll → ℝ) :
    avg (Function.update p d a) (F ∘ join d e) =
    linear (avg (pin (pin p d true) e true) F) (avg (pin (pin p d false) e false) F) a := by
  change Bundles.avg (Function.update p d a) (F ∘ join d e) =
    linear (Bundles.avg (Bundles.Cell.pin (Bundles.Cell.pin p d true) e true) F)
      (Bundles.avg (Bundles.Cell.pin (Bundles.Cell.pin p d false) e false) F) a
  rw [Bundles.Cell.refresh,Bundles.Cell.fixed,Bundles.Cell.fixed,
    Bundles.Cell.fixed,Bundles.Cell.fixed]
  simp only [Function.comp_apply,join,Function.update_self,linear]

variable {p : Bias} {t : Tab} {v w : ℝ} {d e : Axis}

theorem strict (h : Least p t v w) (hd : d∈live p) (he : e∈live p) (hne : d≠e) :
    ∃ a : I, v<avg (Function.update p d a) (plus t ∘ join d e) ∧
      v<avg (Function.update p d a) (minus t ∘ join d e) := by
  have hh : pin p d true≤pin (pin p d true) e true := by
    intro i
    by_cases hi : i=e
    · subst i
      simp only [pin,Function.update_self,↓reduceIte]
      exact (Function.update p d 1 e).property.2
    simp [pin,hi]
  have hl : pin (pin p d false) e false≤pin p d false := by
    intro i
    by_cases hi : i=e
    · subst i
      simp [pin]
    simp [pin,hi]
  obtain ⟨a,h1,h2⟩ := crossing h.weight ((h.sides hd).2.trans_le (heads_mono h.admissible hh))
    ((heads_mono h.admissible hl).trans_lt (h.sides hd).1) (h.high hd he hne) (h.low hd he hne)
  exact ⟨a,by rw [copy_mix];exact h1,by rw [copy_mix];exact h2⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Sync
