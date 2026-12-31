import TenF3Extra
import TenSparse9
import TenSWARSub

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3Comb
open BinaryReduction.Rigidity
open Bundles.Masks
open DenseFive (Pattern)

set_option exponentiation.threshold 1100
set_option maxRecDepth 16000
set_option maxHeartbeats 25000000

private def t517Proof : Proof :=
  (.merge 2 7 (.wire 4 4 521 275 568) (.wire 0 0 0 0 0) (.order 5 8 true false true false (.merge 7 8 (.wire 128 128 515 57 568) (.wire 1 1 288 568 786) (.wire 0 0 0 0 0) (.wire 128 128 515 57 568) (.wire 33 129 160 530 530)) (.merge 5 7 (.wire 32 32 521 275 786) (.wire 128 128 521 275 786) (.wire 129 129 280 536 770) (.wire 1 1 288 568 786) (.wire 0 0 0 0 0))) (.wire 1 1 292 568 790) (.wire 4 4 9 275 568))
theorem t517_can : Can ten t517.rows :=
  TenSparse9.can_of_flex (i := 0) (j := 6) (P := t517Proof) (by decide)

private def t3355Proof : Proof :=
  (.merge 0 6 (.wire 1 1 166 534 568) (.order 3 5 false true false true (.merge 3 9 (.wire 8 8 66 224 166) (.wire 66 192 134 560 560) (.wire 512 512 66 224 166) (.wire 0 0 0 0 0) (.wire 6 6 56 200 224)) (.merge 5 9 (.wire 32 32 66 200 142) (.wire 66 192 134 536 536) (.wire 512 512 66 200 142) (.wire 0 0 0 0 0) (.wire 6 6 56 200 224))) (.wire 0 0 0 0 0) (.wire 1 1 18 166 568) (.wire 2 2 137 568 673))
theorem t3355_can : Can ten t3355.rows :=
  TenSparse9.can_of_flex (i := 1) (j := 8) (P := t3355Proof) (by decide)

private def t3380Proof : Proof :=
  (.order 3 6 false true true false (.merge 3 7 (.merge 0 1 (.wire 1 1 300 600 884) (.wire 8 8 518 592 338) (.wire 0 0 0 0 0) (.wire 0 0 0 0 0) (.wire 9 336 336 517 524)) (.merge 0 1 (.wire 1 1 560 592 420) (.wire 192 518 560 338 420) (.wire 0 0 0 0 0) (.wire 0 0 0 0 0) (.wire 516 193 336 560 420)) (.merge 5 7 (.wire 32 32 338 519 593) (.wire 128 128 518 592 338) (.wire 513 513 82 82 388) (.wire 65 65 292 562 786) (.wire 0 0 0 0 0)) (.merge 0 6 (.wire 1 1 292 570 790) (.wire 72 72 544 292 518) (.wire 0 0 0 0 0) (.wire 1 1 274 292 570) (.wire 9 9 258 258 560)) (.merge 0 1 (.wire 1 1 292 292 600) (.wire 72 292 518 338 568) (.wire 0 0 0 0 0) (.wire 0 0 0 0 0) (.wire 73 292 336 517 568))) (.merge 5 8 (.merge 4 9 (.wire 16 16 36 36 201) (.wire 36 544 518 201 201) (.wire 34 36 513 578 201) (.wire 1 1 36 36 82) (.wire 32 32 6 6 201)) (.merge 0 1 (.wire 1 1 388 388 536) (.wire 200 388 518 536 338) (.wire 0 0 0 0 0) (.wire 0 0 0 0 0) (.wire 516 516 336 201 408)) (.merge 0 3 (.wire 513 133 388 338 594) (.wire 512 512 200 388 338) (.wire 0 0 0 0 0) (.wire 513 133 388 338 594) (.wire 80 80 513 513 388)) (.wire 192 82 164 529 545) (.merge 0 9 (.wire 1 1 82 82 164) (.wire 82 164 200 518 568) (.wire 0 0 0 0 0) (.wire 1 1 18 18 36) (.wire 6 6 56 201 240))))
theorem t3380_impossible {p : Bias} {t : Tab} {w : ℝ} {r : Axis}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h11 : (live p).card = 11)
    (hp : Pattern p t r ten t3380) : False :=
  TenSWARSub.sparse9_direct_impossible ht hr hn h11 hp (P := t3380Proof) (by decide)

private def t3710Proof : Proof :=
  (.merge 0 6 (.wire 1 1 166 534 568) (.order 3 5 false true false true (.merge 3 9 (.wire 8 8 66 224 166) (.wire 66 192 134 560 560) (.wire 512 512 66 224 166) (.wire 0 0 0 0 0) (.wire 6 6 56 200 224)) (.merge 5 9 (.wire 32 32 66 200 142) (.wire 66 192 134 536 536) (.wire 512 512 66 200 142) (.wire 0 0 0 0 0) (.wire 6 6 56 200 224))) (.wire 0 0 0 0 0) (.wire 1 1 18 166 568) (.wire 2 2 137 568 673))
theorem t3710_can : Can ten t3710.rows :=
  TenSparse9.can_of_flex (i := 1) (j := 8) (P := t3710Proof) (by decide)

private def t3735Proof : Proof :=
  (.merge 5 9 (.merge 1 4 (.wire 2 2 33 168 201) (.wire 0 0 0 0 0) (.wire 33 80 80 133 164) (.wire 32 32 66 193 135) (.wire 2 2 33 40 201)) (.order 3 6 false true true true (.merge 3 7 (.wire 8 8 82 519 593) (.wire 18 528 134 193 577) (.wire 128 128 82 515 593) (.wire 0 0 0 0 0) (.wire 6 6 73 536 593)) (.merge 6 7 (.wire 64 64 26 519 537) (.wire 18 528 134 137 521) (.wire 128 128 26 515 537) (.wire 0 0 0 0 0) (.wire 6 6 73 592 537))) (.wire 6 6 513 528 201) (.wire 1 1 18 56 166) (.wire 6 6 56 201 209))
theorem t3735_can : Can ten t3735.rows :=
  TenSparse9.can_of_flex (i := 1) (j := 8) (P := t3735Proof) (by decide)

private def t3815Proof : Proof :=
  (.merge 3 4 (.order 5 6 true false true false (.merge 3 6 (.wire 8 8 545 166 519) (.wire 66 544 544 193 135) (.wire 0 0 0 0 0) (.wire 8 8 545 135 166) (.wire 2 2 137 545 552)) (.merge 6 7 (.wire 64 64 552 46 519) (.wire 1 1 8 8 134) (.wire 2 2 137 552 673) (.wire 9 66 66 545 552) (.wire 6 6 65 65 552))) (.merge 0 6 (.wire 1 1 560 166 534) (.wire 66 192 134 560 560) (.wire 0 0 0 0 0) (.wire 1 1 18 560 166) (.wire 2 2 129 129 560)) (.wire 65 80 513 560 166) (.order 3 7 false true true true (.merge 3 6 (.wire 8 8 166 519 673) (.wire 66 66 544 161 641) (.wire 64 64 166 519 673) (.wire 0 0 0 0 0) (.wire 2 2 137 552 673)) (.merge 6 7 (.wire 64 64 46 519 553) (.wire 0 0 0 0 0) (.wire 2 2 137 672 553) (.wire 66 66 544 41 521) (.wire 64 64 46 519 553))) (.wire 2 2 513 552 201))
theorem t3815_can : Can ten t3815.rows :=
  TenSparse9.can_of_flex (i := 1) (j := 8) (P := t3815Proof) (by decide)

private def t4607Proof : Proof :=
  (.order 6 8 false true false true (.merge 0 7 (.wire 5 9 12 338 338) (.wire 0 0 0 0 0) (.merge 1 6 (.wire 2 2 12 388 392) (.wire 0 0 0 0 0) (.wire 4 4 200 336 392) (.wire 6 132 136 274 280) (.wire 2 2 12 388 392)) (.wire 12 66 66 260 265) (.wire 4 4 9 9 338)) (.merge 0 7 (.wire 5 9 12 338 338) (.wire 0 0 0 0 0) (.merge 1 8 (.wire 2 2 12 196 200) (.wire 0 0 0 0 0) (.wire 4 4 200 336 392) (.wire 6 132 136 82 88) (.wire 2 2 12 196 200)) (.wire 12 68 258 258 73) (.wire 4 4 9 9 338)))
theorem t4607_can : Can ten t4607.rows :=
  TenSparse9.can_of_flex (i := 2) (j := 5) (P := t4607Proof) (by decide)

private def t4620Proof : Proof :=
  (.order 6 8 false true false true (.merge 0 7 (.wire 5 9 12 338 338) (.wire 0 0 0 0 0) (.merge 1 6 (.wire 2 2 12 388 392) (.wire 0 0 0 0 0) (.wire 4 4 200 336 392) (.wire 6 132 136 274 280) (.wire 2 2 12 388 392)) (.wire 12 66 66 260 265) (.wire 4 4 9 9 338)) (.merge 0 7 (.wire 5 9 12 338 338) (.wire 0 0 0 0 0) (.merge 1 8 (.wire 2 2 12 196 200) (.wire 0 0 0 0 0) (.wire 4 4 200 336 392) (.wire 6 132 136 82 88) (.wire 2 2 12 196 200)) (.wire 12 68 258 258 73) (.wire 4 4 9 9 338)))
theorem t4620_can : Can ten t4620.rows :=
  TenSparse9.can_of_flex (i := 2) (j := 5) (P := t4620Proof) (by decide)

private def t4885Proof : Proof :=
  (.order 2 5 true false true false (.merge 5 7 (.merge 2 9 (.wire 5 18 18 36 41) (.wire 2 2 16 16 288) (.wire 32 32 18 515 529) (.wire 2 2 16 16 36) (.wire 18 40 40 7 21)) (.merge 0 9 (.wire 5 18 18 137 388) (.wire 0 0 0 0 0) (.wire 18 136 136 518 532) (.wire 2 2 16 16 137) (.wire 5 18 18 137 388)) (.wire 18 388 388 522 536) (.wire 16 16 292 519 554) (.wire 9 9 18 18 292)) (.merge 2 7 (.merge 5 9 (.wire 18 18 36 40 13) (.wire 2 2 16 16 260) (.wire 4 4 18 522 536) (.wire 2 2 16 16 36) (.wire 5 5 18 42 56)) (.merge 3 9 (.wire 18 18 40 137 416) (.wire 0 0 0 0 0) (.wire 18 129 129 546 560) (.wire 2 2 16 16 137) (.wire 18 18 40 137 416)) (.wire 18 416 416 515 529) (.wire 16 16 292 519 554) (.wire 9 9 18 18 292)))
theorem t4885_can : Can ten t4885.rows :=
  TenSparse9.can_of_flex (i := 4) (j := 6) (P := t4885Proof) (by decide)

private def t4914Proof : Proof :=
  (.order 7 8 false true false true (.merge 2 7 (.merge 6 8 (.wire 6 24 24 66 68) (.wire 4 4 24 274 267) (.wire 16 16 6 6 9) (.wire 4 4 24 82 75) (.wire 16 16 6 6 9)) (.wire 2 2 24 24 416) (.merge 0 6 (.wire 9 17 24 416 416) (.wire 0 0 0 0 0) (.wire 16 16 200 416 330) (.wire 128 128 17 17 258) (.wire 16 16 9 9 416)) (.wire 24 80 73 292 292) (.wire 24 36 36 338 331)) (.merge 0 6 (.wire 9 17 24 420 420) (.wire 0 0 0 0 0) (.merge 2 8 (.wire 6 6 24 200 208) (.wire 2 2 24 24 416) (.wire 16 16 200 416 330) (.wire 24 74 82 164 164) (.wire 6 6 24 200 208)) (.wire 24 144 137 262 262) (.wire 16 16 9 9 420)))
theorem t4914_can : Can ten t4914.rows :=
  TenSparse9.can_of_flex (i := 4) (j := 9) (P := t4914Proof) (by decide)

private def t4915Proof : Proof :=
  (.order 2 5 true false true false (.merge 5 7 (.merge 2 9 (.wire 5 18 18 36 41) (.wire 2 2 16 16 288) (.wire 32 32 18 515 529) (.wire 2 2 16 16 36) (.wire 18 40 40 7 21)) (.wire 18 384 384 519 533) (.wire 18 388 388 522 536) (.wire 16 16 292 519 554) (.wire 9 9 18 18 292)) (.merge 2 7 (.merge 5 9 (.wire 18 18 36 40 13) (.wire 2 2 16 16 260) (.wire 4 4 18 522 536) (.wire 2 2 16 16 36) (.wire 5 5 18 42 56)) (.wire 18 384 384 554 568) (.wire 18 416 416 515 529) (.wire 16 16 292 519 554) (.wire 9 9 18 18 292)))
theorem t4915_can : Can ten t4915.rows :=
  TenSparse9.can_of_flex (i := 4) (j := 6) (P := t4915Proof) (by decide)

private def t4929Proof : Proof :=
  (.order 5 8 false true false true (.merge 2 5 (.merge 4 8 (.wire 6 9 9 18 20) (.wire 4 4 9 259 778) (.wire 1 1 6 260 522) (.wire 4 4 9 19 538) (.wire 1 1 6 6 536)) (.wire 2 2 9 9 416) (.merge 3 4 (.wire 9 416 416 515 522) (.wire 0 0 0 0 0) (.wire 1 1 416 560 786) (.wire 32 32 9 9 258) (.wire 1 1 416 416 522)) (.wire 9 17 388 388 536) (.wire 9 132 132 275 794)) (.merge 2 8 (.wire 6 6 9 49 568) (.wire 2 2 9 9 416) (.merge 3 4 (.wire 9 416 416 515 522) (.wire 0 0 0 0 0) (.wire 1 1 416 560 786) (.wire 32 32 9 9 258) (.wire 1 1 416 416 522)) (.wire 9 19 164 164 538) (.wire 6 6 9 49 568)))
theorem t4929_can : Can ten t4929.rows :=
  TenSparse9.can_of_flex (i := 0) (j := 6) (P := t4929Proof) (by decide)

private def t4944Proof : Proof :=
  (.order 5 8 false true false true (.merge 2 5 (.merge 4 8 (.wire 6 9 9 18 20) (.wire 4 4 9 259 778) (.wire 1 1 6 260 522) (.wire 4 4 9 19 538) (.wire 1 1 6 6 536)) (.wire 2 2 9 9 416) (.merge 3 4 (.wire 9 416 416 515 522) (.wire 0 0 0 0 0) (.wire 1 1 416 560 786) (.wire 32 32 9 9 258) (.wire 1 1 416 416 522)) (.wire 9 17 388 388 536) (.merge 1 4 (.wire 6 9 9 258 388) (.wire 4 4 9 273 280) (.wire 0 0 0 0 0) (.wire 6 9 9 258 388) (.wire 1 1 8 8 6))) (.merge 2 8 (.wire 6 6 9 49 568) (.wire 2 2 9 9 416) (.merge 3 4 (.wire 9 416 416 515 522) (.wire 0 0 0 0 0) (.wire 1 1 416 560 786) (.wire 32 32 9 9 258) (.wire 1 1 416 416 522)) (.wire 9 19 164 164 538) (.wire 6 6 9 49 56)))
theorem t4944_can : Can ten t4944.rows :=
  TenSparse9.can_of_flex (i := 0) (j := 6) (P := t4944Proof) (by decide)

private def t5525Proof : Proof :=
  (.order 5 8 false true false true (.merge 2 5 (.merge 4 8 (.wire 6 9 9 18 20) (.wire 4 4 9 259 266) (.wire 1 1 6 260 522) (.wire 4 4 9 19 538) (.wire 1 1 8 8 6)) (.wire 2 2 9 9 384) (.merge 3 4 (.wire 9 416 416 515 522) (.wire 0 0 0 0 0) (.wire 1 1 416 560 786) (.wire 32 32 9 9 258) (.wire 1 1 416 416 522)) (.wire 9 17 388 388 536) (.merge 2 7 (.wire 4 4 9 275 282) (.wire 2 2 9 9 384) (.wire 0 0 0 0 0) (.wire 4 4 9 275 282) (.wire 8 8 6 260 275))) (.merge 2 8 (.wire 4 4 9 49 568) (.wire 2 2 9 49 392) (.merge 3 4 (.wire 9 416 416 515 522) (.wire 0 0 0 0 0) (.wire 1 1 416 560 786) (.wire 32 32 9 9 258) (.wire 1 1 416 416 522)) (.wire 9 19 164 164 538) (.wire 6 6 9 49 56)))
theorem t5525_can : Can ten t5525.rows :=
  TenSparse9.can_of_flex (i := 0) (j := 6) (P := t5525Proof) (by decide)

private def t5529Proof : Proof :=
  (.order 5 8 false true false true (.merge 2 5 (.merge 4 8 (.wire 6 9 9 18 20) (.wire 4 4 9 259 266) (.wire 1 1 6 260 522) (.wire 4 4 9 19 538) (.wire 1 1 8 8 6)) (.wire 2 2 9 9 416) (.merge 3 4 (.wire 9 416 416 515 522) (.wire 0 0 0 0 0) (.wire 1 1 416 560 786) (.wire 32 32 9 9 258) (.wire 1 1 416 416 522)) (.wire 9 17 388 388 536) (.wire 9 132 132 275 282)) (.merge 2 8 (.wire 6 6 9 49 568) (.wire 2 2 9 9 416) (.merge 3 4 (.wire 9 416 416 515 522) (.wire 0 0 0 0 0) (.wire 1 1 416 560 786) (.wire 32 32 9 9 258) (.wire 1 1 416 416 522)) (.wire 9 19 164 164 538) (.wire 6 6 9 49 56)))
theorem t5529_can : Can ten t5529.rows :=
  TenSparse9.can_of_flex (i := 0) (j := 6) (P := t5529Proof) (by decide)

private def t5544Proof : Proof :=
  (.order 5 8 false true false true (.merge 2 5 (.merge 4 8 (.wire 6 9 9 18 20) (.wire 4 4 9 259 266) (.wire 1 1 6 260 522) (.wire 4 4 9 19 538) (.wire 1 1 8 8 6)) (.wire 2 2 9 9 416) (.merge 3 4 (.wire 9 416 416 515 522) (.wire 0 0 0 0 0) (.wire 1 1 416 560 786) (.wire 32 32 9 9 258) (.wire 1 1 416 416 522)) (.wire 9 17 388 388 536) (.merge 1 4 (.wire 6 9 9 258 388) (.wire 4 4 9 273 280) (.wire 0 0 0 0 0) (.wire 6 9 9 258 388) (.wire 1 1 8 8 6))) (.merge 2 8 (.wire 6 6 9 49 568) (.wire 2 2 9 9 416) (.merge 3 4 (.wire 9 416 416 515 522) (.wire 0 0 0 0 0) (.wire 1 1 416 560 786) (.wire 32 32 9 9 258) (.wire 1 1 416 416 522)) (.wire 9 19 164 164 538) (.wire 6 6 9 49 56)))
theorem t5544_can : Can ten t5544.rows :=
  TenSparse9.can_of_flex (i := 0) (j := 6) (P := t5544Proof) (by decide)

private def t7647Proof : Proof :=
  (.order 4 6 true false true false (.merge 6 8 (.merge 0 1 (.wire 5 65 68 568 568) (.wire 36 36 66 66 536) (.wire 6 66 68 568 568) (.wire 0 0 0 0 0) (.wire 64 64 37 517 568)) (.wire 260 56 274 519 553) (.merge 0 9 (.wire 9 9 274 292 54) (.wire 18 36 40 518 536) (.wire 8 8 6 274 292) (.wire 9 9 18 18 36) (.wire 6 25 41 274 292)) (.merge 0 9 (.wire 36 36 25 73 82) (.wire 36 82 104 518 536) (.wire 6 36 40 72 82) (.wire 36 7 56 73 82) (.wire 6 24 36 40 82)) (.wire 4 4 82 568 617)) (.merge 4 8 (.merge 1 9 (.wire 6 18 20 105 105) (.wire 0 0 0 0 0) (.wire 16 16 517 548 105) (.wire 18 18 36 36 73) (.wire 6 18 20 105 105)) (.wire 260 104 322 519 553) (.merge 0 9 (.wire 9 9 292 322 102) (.wire 36 36 66 66 520) (.wire 6 292 322 552 584) (.wire 36 40 66 7 73) (.wire 8 8 6 292 322)) (.merge 0 9 (.wire 36 36 25 73 82) (.wire 36 82 104 518 536) (.wire 6 36 40 72 82) (.wire 36 7 56 73 82) (.wire 6 24 36 40 82)) (.wire 4 4 82 105 569)))
theorem t7647_can : Can ten t7647.rows :=
  TenSparse9.can_of_flex (i := 5) (j := 7) (P := t7647Proof) (by decide)

private def t9114Proof : Proof :=
  (.merge 4 5 (.merge 2 8 (.wire 4 4 82 536 587) (.wire 24 272 73 322 515) (.wire 0 0 0 0 0) (.wire 4 4 82 536 587) (.wire 16 16 66 77 519)) (.wire 288 73 322 515 552) (.wire 66 66 292 524 552) (.wire 4 4 73 82 515) (.order 3 4 true false true false (.merge 4 9 (.wire 16 16 260 77 329) (.wire 260 260 520 73 515) (.wire 12 66 66 260 264) (.wire 4 4 24 73 82) (.wire 3 3 12 24 260)) (.merge 3 9 (.wire 8 8 260 86 338) (.wire 260 260 528 82 515) (.wire 20 65 65 260 272) (.wire 4 4 24 73 82) (.wire 3 3 20 24 260))))
theorem t9114_can : Can ten t9114.rows :=
  TenSparse9.can_of_flex (i := 2) (j := 7) (P := t9114Proof) (by decide)

private def t9116Proof : Proof :=
  (.merge 4 5 (.merge 2 8 (.wire 4 4 82 536 587) (.wire 24 272 73 322 515) (.wire 0 0 0 0 0) (.wire 4 4 82 536 587) (.wire 16 16 66 77 519)) (.wire 288 73 322 515 552) (.wire 66 66 292 524 552) (.wire 4 4 73 82 515) (.order 3 4 true false true false (.merge 4 9 (.wire 16 16 260 77 329) (.wire 260 260 520 73 515) (.wire 12 66 66 260 264) (.wire 4 4 24 73 82) (.wire 3 3 12 24 260)) (.merge 3 9 (.wire 8 8 260 86 338) (.wire 260 260 528 82 515) (.wire 20 65 65 260 272) (.wire 4 4 24 73 82) (.wire 3 3 20 24 260))))
theorem t9116_can : Can ten t9116.rows :=
  TenSparse9.can_of_flex (i := 2) (j := 7) (P := t9116Proof) (by decide)

private def t9119Proof : Proof :=
  (.merge 4 5 (.merge 2 8 (.wire 4 4 82 536 587) (.wire 24 272 73 322 515) (.wire 0 0 0 0 0) (.wire 4 4 82 536 587) (.wire 16 16 66 77 519)) (.wire 288 73 322 515 552) (.wire 66 66 292 524 552) (.wire 4 4 73 82 515) (.order 3 4 true false true false (.merge 4 9 (.wire 16 16 260 77 329) (.wire 260 260 520 73 515) (.wire 12 66 66 260 264) (.wire 4 4 24 73 82) (.wire 3 3 12 24 260)) (.merge 3 9 (.wire 8 8 260 86 338) (.wire 260 260 528 82 515) (.wire 20 65 65 260 272) (.wire 4 4 24 73 82) (.wire 3 3 20 24 260))))
theorem t9119_can : Can ten t9119.rows :=
  TenSparse9.can_of_flex (i := 2) (j := 7) (P := t9119Proof) (by decide)

private def t9310Proof : Proof :=
  (.order 2 8 false true false true (.merge 2 5 (.wire 4 4 73 338 283) (.wire 40 73 515 338 816) (.wire 288 67 67 280 568) (.wire 260 260 73 536 595) (.wire 8 8 338 519 788)) (.merge 5 8 (.wire 32 32 73 519 590) (.wire 260 260 73 536 595) (.wire 8 8 338 519 788) (.wire 40 73 82 519 564) (.wire 36 67 67 524 568)))
theorem t9310_can : Can ten t9310.rows :=
  TenSparse9.can_of_flex (i := 3) (j := 7) (P := t9310Proof) (by decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3Comb
