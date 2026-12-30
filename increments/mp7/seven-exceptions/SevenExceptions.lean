import MaskValue
import NineExtra
namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Masks
set_option maxRecDepth 12000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 1100

def q213 : Tuple := ⟨(232,232),(232,232),(59520,59520),(60032,60032),(60096,60096)⟩
def q213Proof : Proof :=
  (.order 1 5 true false true false (.merge 2 5 (.merge 1 8 (.wire 2 2 28 133 201) (.wire 5 260 24 73 336) (.wire 4 4 336 281 201) (.merge 0 3 (.wire 3 17 132 132 82) (.wire 6 24 132 82 200) (.wire 2 2 4 4 192) (.wire 3 20 132 82 193) (.wire 4 4 16 16 192)) (.wire 4 4 26 82 201)) (.wire 3 160 56 201 338) (.wire 3 26 304 416 201) (.merge 0 7 (.merge 0 6 (.wire 1 1 260 30 282) (.wire 0 0 0 0 0) (.wire 4 4 66 72 10) (.wire 3 3 24 24 260) (.wire 1 1 260 260 26)) (.wire 6 6 24 200 336) (.wire 4 4 26 200 338) (.wire 5 24 260 73 336) (.merge 0 6 (.wire 1 1 260 30 282) (.wire 6 6 72 24 336) (.wire 4 4 66 72 10) (.wire 3 3 24 24 260) (.wire 9 260 260 19 26))) (.wire 24 136 7 133 274)) (.merge 1 8 (.wire 2 2 56 165 201) (.merge 0 7 (.wire 5 260 56 73 368) (.wire 260 260 24 24 160) (.wire 4 4 56 200 368) (.wire 5 260 24 73 336) (.wire 260 260 56 73 97)) (.wire 5 5 56 336 416) (.wire 48 160 7 82 201) (.merge 4 5 (.wire 16 16 6 6 201) (.wire 2 2 40 164 141) (.wire 6 6 40 72 96) (.wire 4 4 24 80 73) (.wire 6 18 24 132 136))))
theorem q213_weak : Weak nine q213 :=
  weak (P:=q213Proof) (by decide)

def q214 : Tuple := ⟨(232,232),(232,232),(59520,59520),(60032,60032),(60104,60104)⟩
def q214Proof : Proof :=
  (.order 0 4 true false true false (.merge 1 8 (.merge 0 2 (.wire 1 1 2 2 248) (.wire 2 2 36 36 200) (.wire 2 2 164 200 60) (.wire 2 2 160 56 201) (.wire 2 2 33 201 248)) (.wire 5 260 56 336 201) (.merge 0 3 (.wire 1 1 164 340 432) (.wire 256 256 4 4 40) (.wire 0 0 0 0 0) (.wire 1 1 48 80 160) (.wire 257 5 36 464 240)) (.wire 3 52 168 86 201) (.merge 4 5 (.wire 6 18 20 201 201) (.wire 2 2 44 164 201) (.wire 6 36 40 66 72) (.wire 4 4 26 82 201) (.wire 6 18 24 132 136))) (.merge 7 8 (.merge 0 1 (.wire 1 1 56 164 216) (.merge 4 6 (.merge 2 5 (.wire 4 4 18 24 130) (.wire 40 40 18 130 144) (.wire 2 2 128 128 24) (.wire 6 24 24 130 132) (.wire 8 8 16 16 128)) (.wire 6 6 40 160 200) (.wire 8 8 130 38 164) (.wire 24 40 48 130 130) (.merge 1 2 (.wire 2 2 136 56 176) (.wire 0 0 0 0 0) (.wire 128 128 20 44 56) (.wire 18 18 40 136 160) (.wire 2 2 128 128 56))) (.wire 6 52 56 194 200) (.wire 5 5 56 208 232) (.merge 0 3 (.wire 1 1 132 52 176) (.merge 4 6 (.wire 16 16 128 128 44) (.wire 4 4 128 128 40) (.wire 8 8 128 128 36) (.wire 128 128 24 40 48) (.wire 128 128 20 44 56)) (.wire 0 0 0 0 0) (.wire 1 1 128 128 48) (.wire 20 36 48 129 129))) (.wire 24 7 262 105 368) (.merge 0 2 (.merge 1 6 (.merge 1 8 (.wire 2 2 33 25 56) (.wire 0 0 0 0 0) (.wire 257 257 24 40 48) (.wire 1 1 32 32 18) (.wire 2 2 33 25 56)) (.wire 1 1 104 56 336) (.wire 33 257 288 88 88) (.wire 24 24 33 33 258) (.wire 9 33 40 274 274)) (.merge 2 4 (.merge 3 6 (.wire 8 8 6 292 290) (.wire 0 0 0 0 0) (.wire 4 4 96 322 290) (.wire 32 32 6 12 258) (.wire 8 8 6 292 290)) (.wire 32 32 24 24 258) (.wire 2 2 288 288 88) (.wire 32 32 6 6 72) (.wire 8 8 38 262 352)) (.wire 6 36 40 66 72) (.wire 32 32 259 89 90) (.wire 3 258 288 56 89)) (.wire 48 7 82 164 201) (.merge 0 1 (.wire 1 1 52 164 216) (.wire 2 2 28 44 240) (.wire 6 56 82 164 200) (.wire 4 4 80 56 201) (.wire 0 0 0 0 0))))
theorem q214_weak : Weak nine q214 :=
  weak (P:=q214Proof) (by decide)

def q230 : Tuple := ⟨(232,232),(232,232),(59520,59520),(60032,60032),(61152,61152)⟩
def q230Proof : Proof :=
  (.order 0 7 true false true false (.merge 3 7 (.merge 0 2 (.wire 1 1 56 330 338) (.wire 6 6 72 56 368) (.wire 8 8 6 308 338) (.wire 3 9 40 304 338) (.wire 8 8 3 257 258)) (.wire 160 48 7 193 338) (.wire 48 48 7 193 454) (.merge 4 5 (.wire 16 16 7 73 262) (.wire 3 40 258 288 73) (.wire 8 8 7 37 322) (.wire 5 24 73 262 338) (.wire 8 8 272 272 7)) (.wire 36 7 56 73 338)) (.merge 1 8 (.wire 2 2 56 165 201) (.wire 260 132 56 336 201) (.wire 261 56 336 164 201) (.wire 7 56 82 164 201) (.wire 6 36 56 82 201)))
theorem q230_weak : Weak nine q230 :=
  weak (P:=q230Proof) (by decide)

def q231 : Tuple := ⟨(232,232),(232,232),(59520,59520),(60032,60032),(61160,61160)⟩
def q231Proof : Proof :=
  (.order 0 4 true false true false (.merge 3 7 (.merge 2 5 (.merge 1 4 (.wire 4 4 10 67 73) (.wire 4 4 9 9 336) (.wire 4 4 257 73 328) (.wire 4 4 73 259 330) (.wire 4 4 8 8 322)) (.wire 3 9 40 304 338) (.wire 8 8 3 33 258) (.merge 1 4 (.wire 5 9 12 322 322) (.wire 5 5 24 72 336) (.wire 1 1 4 4 88) (.wire 3 5 6 72 72) (.wire 8 8 5 5 322)) (.wire 8 8 7 259 276)) (.wire 160 48 7 193 338) (.merge 1 4 (.wire 2 2 37 193 420) (.wire 16 16 5 65 260) (.wire 5 33 36 464 464) (.merge 1 8 (.wire 2 2 37 164 193) (.wire 0 0 0 0 0) (.wire 257 5 260 224 224) (.wire 3 5 6 192 192) (.wire 2 2 36 36 193)) (.wire 0 0 0 0 0)) (.wire 7 56 73 262 368) (.merge 1 4 (.wire 36 36 11 73 322) (.wire 4 4 65 65 56) (.wire 5 33 36 344 344) (.wire 36 36 73 259 330) (.wire 36 40 7 73 322))) (.merge 1 8 (.merge 0 2 (.merge 3 7 (.wire 2 2 41 49 88) (.wire 1 1 2 2 160) (.wire 2 2 17 33 48) (.wire 2 2 24 41 49) (.wire 2 2 33 25 56)) (.merge 2 4 (.wire 2 2 12 164 232) (.wire 2 2 24 48 40) (.wire 2 2 160 56 152) (.wire 2 2 36 36 200) (.wire 2 2 8 8 164)) (.wire 2 2 52 52 200) (.wire 2 2 48 168 217) (.wire 2 2 56 152 161)) (.wire 5 260 56 336 201) (.merge 8 6 (.merge 4 7 (.wire 256 256 25 52 45) (.wire 256 256 4 4 40) (.wire 256 256 9 9 36) (.wire 256 256 24 41 49) (.wire 256 256 36 56 29)) (.wire 5 5 80 56 232) (.wire 0 0 0 0 0) (.wire 256 256 24 24 161) (.merge 0 3 (.wire 1 1 272 20 420) (.wire 260 272 20 168 168) (.wire 0 0 0 0 0) (.wire 1 1 16 16 160) (.wire 272 20 36 385 161))) (.wire 7 56 82 164 201) (.merge 0 1 (.wire 1 1 36 36 216) (.wire 2 2 36 36 216) (.wire 6 36 56 82 200) (.wire 4 4 80 56 105) (.wire 0 0 0 0 0))))
theorem q231_weak : Weak nine q231 :=
  weak (P:=q231Proof) (by decide)

def q2065 : Tuple := ⟨(232,232),(232,232),(59552,59552),(60032,60032),(59552,59552)⟩
def q2065Proof : Proof :=
  (.order 0 8 false true false true (.merge 0 1 (.wire 1 1 56 420 460) (.wire 6 132 56 200 338) (.merge 2 7 (.wire 4 4 56 56 322) (.wire 2 2 56 416 456) (.wire 160 160 258 82 336) (.wire 36 260 320 50 82) (.merge 2 8 (.wire 4 4 56 82 106) (.wire 2 2 288 56 328) (.wire 0 0 0 0 0) (.wire 2 2 4 4 80) (.wire 6 36 40 66 72))) (.wire 260 320 56 81 165) (.wire 5 260 56 336 201)) (.merge 1 8 (.wire 2 2 56 165 201) (.wire 5 65 56 336 420) (.wire 5 260 56 336 201) (.wire 6 132 56 82 201) (.merge 2 7 (.wire 4 4 56 56 67) (.wire 2 2 161 56 201) (.wire 3 129 160 56 82) (.wire 5 36 65 50 82) (.wire 6 37 56 73 82))))
theorem q2065_weak : Weak nine q2065 :=
  weak (P:=q2065Proof) (by decide)

def q6756 : Tuple := ⟨(232,232),(232,232),(59616,59616),(61056,61056),(59616,59616)⟩
def q6756Proof : Proof :=
  (.order 0 1 true false false true (.merge 1 2 (.wire 2 2 56 201 497) (.merge 6 7 (.wire 5 65 68 56 56) (.wire 5 24 132 272 137) (.wire 1 1 56 280 420) (.wire 5 65 56 292 344) (.wire 4 4 41 56 337)) (.wire 5 5 56 336 488) (.wire 3 160 56 201 338) (.wire 3 3 56 416 472)) (.merge 1 4 (.merge 2 7 (.wire 4 4 11 322 329) (.wire 3 160 160 74 321) (.wire 2 2 73 73 416) (.wire 6 34 73 73 292) (.wire 36 36 11 73 322)) (.wire 5 272 56 201 420) (.merge 4 8 (.wire 16 16 5 73 164) (.wire 5 5 40 456 480) (.wire 5 5 40 40 320) (.wire 5 5 80 56 232) (.wire 5 5 56 200 240)) (.merge 0 2 (.wire 1 1 40 458 482) (.wire 6 40 72 292 322) (.wire 2 2 256 256 40) (.wire 3 40 160 257 394) (.wire 2 2 40 288 73)) (.wire 40 40 7 322 453)))
theorem q6756_weak : Weak nine q6756 :=
  weak (P:=q6756Proof) (by decide)

def q19258 : Tuple := ⟨(128,128),(232,232),(43136,43136),(43136,43136),(43136,43136)⟩
def q24142 : Tuple := ⟨(254,254),(128,128),(51336,60074),(51336,60074),(51336,60074)⟩
def q24142Proof : Proof :=
  (.order 0 6 true false true false (.merge 2 6 (.wire 3 5 6 56 56) (.wire 3 56 416 201 338) (.wire 0 0 0 0 0) (.wire 1 1 6 6 56) (.wire 3 3 56 140 276)) (.merge 4 8 (.merge 6 7 (.wire 72 80 7 7 56) (.wire 1 1 2 2 56) (.wire 16 16 7 140 139) (.wire 4 4 3 3 80) (.wire 48 48 7 73 74)) (.wire 0 0 0 0 0) (.wire 40 40 7 322 325) (.wire 2 2 4 4 56) (.merge 4 6 (.wire 16 16 7 164 163) (.wire 0 0 0 0 0) (.wire 65 66 40 40 7) (.wire 1 1 2 2 160) (.wire 16 16 7 140 139))))
theorem q24142_weak : Weak nine q24142 :=
  weak (P:=q24142Proof) (by decide)

theorem remaining_one {U : Tuple} (he : U∈nineExtra) :
    U=q19258 ∨ Weak nine U := by
  rw [show nineExtra=[q213,q214,q230,q231,q2065,q6756,q19258,q24142] by rfl] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inr q213_weak
  · exact .inr q214_weak
  · exact .inr q230_weak
  · exact .inr q231_weak
  · exact .inr q2065_weak
  · exact .inr q6756_weak
  · exact .inl rfl
  · exact .inr q24142_weak

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Masks
