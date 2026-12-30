import OrbitStore
import MaskValue
import TenSparse9

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Masks

set_option exponentiation.threshold 1100
set_option maxRecDepth 15000
set_option maxHeartbeats 18000000

def t8947 : Tuple := ⟨(41088,41088),(34944,34944),(34944,34944),(51328,51328),(43136,43136)⟩
def t9474 : Tuple := ⟨(34944,63728),(59520,59520),(41088,41088),(41088,41088),(61162,61162)⟩
def t9476 : Tuple := ⟨(34944,63728),(59520,59520),(41088,41088),(41088,41088),(65258,65258)⟩
def t9643 : Tuple := ⟨(34944,63728),(65256,65256),(41088,41088),(41088,41088),(65258,65258)⟩
def t9662 : Tuple := ⟨(49280,49280),(41088,41088),(49280,49280),(41088,41088),(34944,34944)⟩
def t9666 : Tuple := ⟨(43136,43136),(43136,43136),(32768,32768),(57472,57472),(57472,57472)⟩
def t9667 : Tuple := ⟨(43136,43136),(43136,43136),(32768,32768),(57472,57472),(57504,57504)⟩
def t9668 : Tuple := ⟨(43136,43136),(43136,43136),(32768,32768),(57472,57472),(61664,61664)⟩
def t9673 : Tuple := ⟨(43136,43136),(43136,43136),(32768,32768),(61568,61568),(61568,61568)⟩
def t9674 : Tuple := ⟨(43136,43136),(43136,43136),(32768,32768),(61568,61568),(61664,61664)⟩
def t9710 : Tuple := ⟨(43688,43688),(43688,43688),(32768,32768),(61664,61664),(61664,61664)⟩
def t9714 : Tuple := ⟨(34944,34944),(43136,43136),(32768,32768),(41088,41088),(61664,61664)⟩

def tenExtra : List Tuple := [t8947, t9474, t9476, t9643, t9662, t9666, t9667, t9668, t9673, t9674, t9710, t9714]

def tenExtraStore : Store ten tenExtra :=
  packExtra (z := 0xf0e0f0e0a080a08080008000a880a88088808880f0e0f0e0f0e0f0e080008000aaa8aaa8aaa8aaa8f0e0f0e0f080f08080008000a880a880a880a880f080f080f080f08080008000a880a880a880a880f0e0f0e0e080e08080008000a880a880a880a880e0a0e0a0e080e08080008000a880a880a880a880e080e080e080e08080008000a880a880a880a88088808880a080a080c080c080a080a080c080c080feeafeeaa080a080a080a080fee8fee8f8f08880feeafeeaa080a080a080a080e880e880f8f08880eeeaeeeaa080a080a080a080e880e880f8f08880a880a880c880c8808880888088808880a080a080) (len := 12) (by decide) (by decide) (by decide)

def t9474Proof : Proof :=
  (.merge 4 5 (.merge 2 8 (.wire 4 4 82 536 587) (.wire 24 272 73 322 515) (.wire 0 0 0 0 0) (.wire 4 4 82 536 587) (.wire 16 16 66 77 519)) (.wire 288 73 322 515 552) (.wire 66 66 292 524 552) (.wire 4 4 73 82 515) (.order 3 4 true false true false (.merge 4 9 (.wire 16 16 260 77 329) (.wire 260 260 520 73 515) (.wire 12 66 66 260 264) (.wire 4 4 24 73 82) (.wire 3 3 12 24 260)) (.merge 3 9 (.wire 8 8 260 86 338) (.wire 260 260 528 82 515) (.wire 20 65 65 260 272) (.wire 4 4 24 73 82) (.wire 3 3 20 24 260))))
theorem t9474_can : Can ten t9474.rows :=
  Seven.TenSparse9.can_of_flex (i := 2) (j := 7) (P := t9474Proof) (by decide)

def t9476Proof : Proof :=
  (.merge 4 5 (.merge 2 8 (.wire 4 4 82 536 587) (.wire 24 272 73 322 515) (.wire 0 0 0 0 0) (.wire 4 4 82 536 587) (.wire 16 16 66 77 519)) (.wire 288 73 322 515 552) (.wire 66 66 292 524 552) (.wire 4 4 73 82 515) (.order 3 4 true false true false (.merge 4 9 (.wire 16 16 260 77 329) (.wire 260 260 520 73 515) (.wire 12 66 66 260 264) (.wire 4 4 24 73 82) (.wire 3 3 12 24 260)) (.merge 3 9 (.wire 8 8 260 86 338) (.wire 260 260 528 82 515) (.wire 20 65 65 260 272) (.wire 4 4 24 73 82) (.wire 3 3 20 24 260))))
theorem t9476_can : Can ten t9476.rows :=
  Seven.TenSparse9.can_of_flex (i := 2) (j := 7) (P := t9476Proof) (by decide)

def t9643Proof : Proof :=
  (.order 4 5 false true false true (.merge 4 9 (.merge 5 8 (.wire 20 36 48 65 65) (.wire 16 16 65 261 326) (.wire 1 1 20 20 66) (.wire 16 16 65 37 102) (.wire 1 1 20 20 66)) (.wire 65 257 322 552 552) (.merge 2 8 (.wire 36 65 65 516 552) (.wire 512 512 65 289 354) (.wire 0 0 0 0 0) (.wire 36 65 65 516 552) (.wire 1 1 66 66 516)) (.wire 4 4 65 65 56) (.merge 1 8 (.wire 3 65 66 56 56) (.wire 0 0 0 0 0) (.wire 1 1 56 336 356) (.wire 16 16 3 3 36) (.wire 1 1 66 66 56))) (.merge 1 8 (.wire 3 65 66 568 568) (.wire 0 0 0 0 0) (.merge 5 9 (.wire 36 36 65 273 336) (.wire 65 261 324 536 536) (.wire 65 516 516 273 336) (.wire 4 4 65 65 56) (.wire 1 1 56 336 356)) (.wire 17 65 82 548 548) (.wire 1 1 66 66 568)))
theorem t9643_can : Can ten t9643.rows :=
  Seven.TenSparse9.can_of_flex (i := 0) (j := 7) (P := t9643Proof) (by decide)

def t9674Proof : Proof :=
  (.order 2 5 true true false true (.merge 2 7 (.wire 4 4 545 337 888) (.wire 513 81 416 416 536) (.wire 128 128 545 337 888) (.wire 0 0 0 0 0) (.merge 4 9 (.wire 17 24 73 292 292) (.wire 4 4 256 256 513) (.wire 65 65 292 524 552) (.wire 4 4 32 32 73) (.wire 1 1 28 280 292))) (.merge 5 7 (.wire 32 32 517 337 860) (.wire 513 81 388 388 536) (.wire 128 128 517 337 860) (.wire 0 0 0 0 0) (.merge 4 9 (.wire 17 24 73 292 292) (.wire 32 32 256 256 513) (.wire 65 65 292 524 552) (.wire 4 4 32 32 73) (.wire 1 1 56 280 292))))
theorem t9674_can : Can ten t9674.rows :=
  Seven.TenSparse9.can_of_flex (i := 0) (j := 1) (P := t9674Proof) (by decide)

def t9714Proof : Proof :=
  (.order 4 9 false true false true (.merge 4 5 (.wire 24 144 201 519 582) (.wire 132 160 7 515 552) (.wire 67 67 164 552 652) (.wire 132 132 515 536 83) (.wire 128 128 536 519 31)) (.merge 5 9 (.wire 40 160 23 86 201) (.wire 132 132 19 536 579) (.wire 128 128 536 23 527) (.wire 132 160 7 19 56) (.wire 56 67 67 164 156)))
theorem t9714_can : Can ten t9714.rows :=
  Seven.TenSparse9.can_of_flex (i := 2) (j := 8) (P := t9714Proof) (by decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Masks
