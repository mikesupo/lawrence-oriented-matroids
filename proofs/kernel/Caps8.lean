import Fast
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32000
namespace SAIL.Lawrence.Finite.Kernel.R8
def row0 : Fn := fun z => fiveFlag z 8
theorem row0_ok : row0 = cap 8 0 := by funext z; rfl
def tab1 : Tree := (.fork 28151 (.fork 28095 (.fork 28087 (.leaf ⟨6,6,6,6,6⟩ 2)
    (.leaf ⟨6,6,6,6,7⟩ 1))
    (.fork 28150 (.leaf ⟨6,6,6,7,7⟩ 0)
    (.leaf ⟨6,6,7,6,6⟩ 1)))
    (.fork 28662 (.fork 28159 (.leaf ⟨6,6,7,6,7⟩ 0)
    (.leaf ⟨6,6,7,7,7⟩ 0))
    (.fork 28663 (.leaf ⟨6,7,7,6,6⟩ 0)
    (.fork 32758 (.leaf ⟨6,7,7,6,7⟩ 0)
    (.leaf ⟨7,7,7,6,6⟩ 0)))))
theorem tab1_ok : every (fun p => recompute 8 0 row0 p.1 == p.2) tab1 = true :=
  by decide +kernel
def row1 := readRow 8 1 tab1
theorem row1_ok : row1 = cap 8 1 :=
  check_row 8 0 row0 row0_ok tab1 tab1_ok
def tab2LL : Tree := (.fork 23469 (.fork 23406 (.leaf ⟨5,5,5,5,5⟩ 4)
    (.fork 23414 (.leaf ⟨5,5,5,5,6⟩ 3)
    (.leaf ⟨5,5,5,6,6⟩ 1)))
    (.fork 23478 (.fork 23470 (.leaf ⟨5,5,6,5,5⟩ 3)
    (.leaf ⟨5,5,6,5,6⟩ 2))
    (.fork 23533 (.leaf ⟨5,5,6,6,6⟩ 0)
    (.leaf ⟨5,5,7,5,5⟩ 1))))
theorem tab2LL_ok : every (fun p => recompute 8 1 row1 p.1 == p.2) tab2LL = true :=
  by decide +kernel
def tab2LR : Tree := (.fork 23982 (.fork 23542 (.leaf ⟨5,5,7,5,6⟩ 1)
    (.fork 23981 (.leaf ⟨5,5,7,6,6⟩ 0)
    (.leaf ⟨5,6,6,5,5⟩ 1)))
    (.fork 23991 (.fork 23983 (.leaf ⟨5,6,6,5,6⟩ 0)
    (.leaf ⟨5,6,6,5,7⟩ 0))
    (.fork 24045 (.leaf ⟨5,6,6,6,7⟩ 0)
    (.leaf ⟨5,6,7,5,5⟩ 0))))
theorem tab2LR_ok : every (fun p => recompute 8 1 row1 p.1 == p.2) tab2LR = true :=
  by decide +kernel
def tab2L : Tree := .fork 23534 tab2LL tab2LR
theorem tab2L_ok : every (fun p => recompute 8 1 row1 p.1 == p.2) tab2L = true :=
  by rw [tab2L, every, Bool.and_eq_true]; exact ⟨tab2LL_ok, tab2LR_ok⟩
def tab2RL : Tree := (.fork 24558 (.fork 24047 (.leaf ⟨5,6,7,5,6⟩ 0)
    (.fork 24055 (.leaf ⟨5,6,7,5,7⟩ 0)
    (.leaf ⟨5,6,7,6,7⟩ 0)))
    (.fork 24567 (.fork 24566 (.leaf ⟨5,7,7,5,6⟩ 0)
    (.leaf ⟨5,7,7,6,6⟩ 0))
    (.fork 28077 (.leaf ⟨5,7,7,6,7⟩ 0)
    (.leaf ⟨6,6,6,5,5⟩ 0))))
theorem tab2RL_ok : every (fun p => recompute 8 1 row1 p.1 == p.2) tab2RL = true :=
  by decide +kernel
def tab2RR : Tree := (.fork 28159 (.fork 28141 (.fork 28095 (.leaf ⟨6,6,6,5,7⟩ 0)
    (.leaf ⟨6,6,6,7,7⟩ 0))
    (.fork 28143 (.leaf ⟨6,6,7,5,5⟩ 0)
    (.leaf ⟨6,6,7,5,7⟩ 0)))
    (.fork 28655 (.fork 28654 (.leaf ⟨6,6,7,7,7⟩ 0)
    (.leaf ⟨6,7,7,5,6⟩ 0))
    (.fork 32758 (.leaf ⟨6,7,7,5,7⟩ 0)
    (.leaf ⟨7,7,7,6,6⟩ 0))))
theorem tab2RR_ok : every (fun p => recompute 8 1 row1 p.1 == p.2) tab2RR = true :=
  by decide +kernel
def tab2R : Tree := .fork 28079 tab2RL tab2RR
theorem tab2R_ok : every (fun p => recompute 8 1 row1 p.1 == p.2) tab2R = true :=
  by rw [tab2R, every, Bool.and_eq_true]; exact ⟨tab2RL_ok, tab2RR_ok⟩
def tab2 : Tree := .fork 24046 tab2L tab2R
theorem tab2_ok : every (fun p => recompute 8 1 row1 p.1 == p.2) tab2 = true :=
  by rw [tab2, every, Bool.and_eq_true]; exact ⟨tab2L_ok, tab2R_ok⟩
def row2 := readRow 8 2 tab2
theorem row2_ok : row2 = cap 8 2 :=
  check_row 8 1 row1 row1_ok tab2 tab2_ok
def tab3LLL : Tree := (.fork 18789 (.fork 18733 (.fork 18725 (.leaf ⟨4,4,4,4,4⟩ 8)
    (.leaf ⟨4,4,4,4,5⟩ 7))
    (.fork 18788 (.leaf ⟨4,4,4,5,5⟩ 4)
    (.leaf ⟨4,4,5,4,4⟩ 7)))
    (.fork 18852 (.fork 18797 (.leaf ⟨4,4,5,4,5⟩ 6)
    (.leaf ⟨4,4,5,5,5⟩ 3))
    (.fork 18853 (.leaf ⟨4,4,6,4,4⟩ 4)
    (.leaf ⟨4,4,6,4,5⟩ 4))))
theorem tab3LLL_ok : every (fun p => recompute 8 2 row2 p.1 == p.2) tab3LLL = true :=
  by decide +kernel
def tab3LLR : Tree := (.fork 19300 (.fork 18917 (.fork 18916 (.leaf ⟨4,4,6,5,5⟩ 2)
    (.leaf ⟨4,4,7,4,4⟩ 1))
    (.fork 18925 (.leaf ⟨4,4,7,4,5⟩ 1)
    (.leaf ⟨4,4,7,5,5⟩ 1)))
    (.fork 19302 (.fork 19301 (.leaf ⟨4,5,5,4,4⟩ 4)
    (.leaf ⟨4,5,5,4,5⟩ 3))
    (.fork 19310 (.leaf ⟨4,5,5,4,6⟩ 2)
    (.leaf ⟨4,5,5,5,6⟩ 0))))
theorem tab3LLR_ok : every (fun p => recompute 8 2 row2 p.1 == p.2) tab3LLR = true :=
  by decide +kernel
def tab3LL : Tree := .fork 18861 tab3LLL tab3LLR
theorem tab3LL_ok : every (fun p => recompute 8 2 row2 p.1 == p.2) tab3LL = true :=
  by rw [tab3LL, every, Bool.and_eq_true]; exact ⟨tab3LLL_ok, tab3LLR_ok⟩
def tab3LRL : Tree := (.fork 19428 (.fork 19366 (.fork 19365 (.leaf ⟨4,5,6,4,4⟩ 2)
    (.leaf ⟨4,5,6,4,5⟩ 2))
    (.fork 19374 (.leaf ⟨4,5,6,4,6⟩ 1)
    (.leaf ⟨4,5,6,5,6⟩ 0)))
    (.fork 19430 (.fork 19429 (.leaf ⟨4,5,7,4,4⟩ 1)
    (.leaf ⟨4,5,7,4,5⟩ 1))
    (.fork 19438 (.leaf ⟨4,5,7,4,6⟩ 1)
    (.leaf ⟨4,5,7,5,6⟩ 0))))
theorem tab3LRL_ok : every (fun p => recompute 8 2 row2 p.1 == p.2) tab3LRL = true :=
  by decide +kernel
def tab3LRR : Tree := (.fork 19887 (.fork 19885 (.fork 19879 (.leaf ⟨4,6,6,4,5⟩ 0)
    (.leaf ⟨4,6,6,4,7⟩ 0))
    (.fork 19886 (.leaf ⟨4,6,6,5,5⟩ 0)
    (.leaf ⟨4,6,6,5,6⟩ 0)))
    (.fork 19943 (.fork 19941 (.leaf ⟨4,6,6,5,7⟩ 0)
    (.leaf ⟨4,6,7,4,5⟩ 0))
    (.fork 19949 (.leaf ⟨4,6,7,4,7⟩ 0)
    (.leaf ⟨4,6,7,5,5⟩ 0))))
theorem tab3LRR_ok : every (fun p => recompute 8 2 row2 p.1 == p.2) tab3LRR = true :=
  by decide +kernel
def tab3LR : Tree := .fork 19877 tab3LRL tab3LRR
theorem tab3LR_ok : every (fun p => recompute 8 2 row2 p.1 == p.2) tab3LR = true :=
  by rw [tab3LR, every, Bool.and_eq_true]; exact ⟨tab3LRL_ok, tab3LRR_ok⟩
def tab3L : Tree := .fork 19364 tab3LL tab3LR
theorem tab3L_ok : every (fun p => recompute 8 2 row2 p.1 == p.2) tab3L = true :=
  by rw [tab3L, every, Bool.and_eq_true]; exact ⟨tab3LL_ok, tab3LR_ok⟩
def tab3RLL : Tree := (.fork 23396 (.fork 20454 (.fork 19951 (.leaf ⟨4,6,7,5,6⟩ 0)
    (.leaf ⟨4,6,7,5,7⟩ 0))
    (.fork 20462 (.leaf ⟨4,7,7,4,6⟩ 0)
    (.leaf ⟨4,7,7,5,6⟩ 0)))
    (.fork 23414 (.fork 23398 (.leaf ⟨5,5,5,4,4⟩ 1)
    (.leaf ⟨5,5,5,4,6⟩ 0))
    (.fork 23460 (.leaf ⟨5,5,5,6,6⟩ 0)
    (.leaf ⟨5,5,6,4,4⟩ 0))))
theorem tab3RLL_ok : every (fun p => recompute 8 2 row2 p.1 == p.2) tab3RLL = true :=
  by decide +kernel
def tab3RLR : Tree := (.fork 23542 (.fork 23524 (.fork 23478 (.leaf ⟨5,5,6,4,6⟩ 0)
    (.leaf ⟨5,5,6,6,6⟩ 0))
    (.fork 23526 (.leaf ⟨5,5,7,4,4⟩ 0)
    (.leaf ⟨5,5,7,4,6⟩ 0)))
    (.fork 23974 (.fork 23973 (.leaf ⟨5,5,7,6,6⟩ 0)
    (.leaf ⟨5,6,6,4,5⟩ 0))
    (.fork 23975 (.leaf ⟨5,6,6,4,6⟩ 0)
    (.leaf ⟨5,6,6,4,7⟩ 0))))
theorem tab3RLR_ok : every (fun p => recompute 8 2 row2 p.1 == p.2) tab3RLR = true :=
  by decide +kernel
def tab3RL : Tree := .fork 23462 tab3RLL tab3RLR
theorem tab3RL_ok : every (fun p => recompute 8 2 row2 p.1 == p.2) tab3RL = true :=
  by rw [tab3RL, every, Bool.and_eq_true]; exact ⟨tab3RLL_ok, tab3RLR_ok⟩
def tab3RRL : Tree := (.fork 24055 (.fork 24038 (.fork 24037 (.leaf ⟨5,6,6,6,7⟩ 0)
    (.leaf ⟨5,6,7,4,5⟩ 0))
    (.fork 24039 (.leaf ⟨5,6,7,4,6⟩ 0)
    (.leaf ⟨5,6,7,4,7⟩ 0)))
    (.fork 24566 (.fork 24550 (.leaf ⟨5,6,7,6,7⟩ 0)
    (.leaf ⟨5,7,7,4,6⟩ 0))
    (.fork 24567 (.leaf ⟨5,7,7,6,6⟩ 0)
    (.leaf ⟨5,7,7,6,7⟩ 0))))
theorem tab3RRL_ok : every (fun p => recompute 8 2 row2 p.1 == p.2) tab3RRL = true :=
  by decide +kernel
def tab3RRR : Tree := (.fork 28143 (.fork 28095 (.fork 28079 (.leaf ⟨6,6,6,5,5⟩ 0)
    (.leaf ⟨6,6,6,5,7⟩ 0))
    (.fork 28141 (.leaf ⟨6,6,6,7,7⟩ 0)
    (.leaf ⟨6,6,7,5,5⟩ 0)))
    (.fork 28654 (.fork 28159 (.leaf ⟨6,6,7,5,7⟩ 0)
    (.leaf ⟨6,6,7,7,7⟩ 0))
    (.fork 28655 (.leaf ⟨6,7,7,5,6⟩ 0)
    (.fork 32758 (.leaf ⟨6,7,7,5,7⟩ 0)
    (.leaf ⟨7,7,7,6,6⟩ 0)))))
theorem tab3RRR_ok : every (fun p => recompute 8 2 row2 p.1 == p.2) tab3RRR = true :=
  by decide +kernel
def tab3RR : Tree := .fork 28077 tab3RRL tab3RRR
theorem tab3RR_ok : every (fun p => recompute 8 2 row2 p.1 == p.2) tab3RR = true :=
  by rw [tab3RR, every, Bool.and_eq_true]; exact ⟨tab3RRL_ok, tab3RRR_ok⟩
def tab3R : Tree := .fork 23991 tab3RL tab3RR
theorem tab3R_ok : every (fun p => recompute 8 2 row2 p.1 == p.2) tab3R = true :=
  by rw [tab3R, every, Bool.and_eq_true]; exact ⟨tab3RL_ok, tab3RR_ok⟩
def tab3 : Tree := .fork 19950 tab3L tab3R
theorem tab3_ok : every (fun p => recompute 8 2 row2 p.1 == p.2) tab3 = true :=
  by rw [tab3, every, Bool.and_eq_true]; exact ⟨tab3L_ok, tab3R_ok⟩
def row3 := readRow 8 3 tab3
theorem row3_ok : row3 = cap 8 3 :=
  check_row 8 2 row2 row2_ok tab3 tab3_ok
def tab4LLLL : Tree := (.fork 14171 (.fork 14108 (.leaf ⟨3,3,4,3,3⟩ 15)
    (.fork 14116 (.leaf ⟨3,3,4,3,4⟩ 14)
    (.leaf ⟨3,3,4,4,4⟩ 10)))
    (.fork 14180 (.fork 14172 (.leaf ⟨3,3,5,3,3⟩ 11)
    (.leaf ⟨3,3,5,3,4⟩ 11))
    (.fork 14235 (.leaf ⟨3,3,5,4,4⟩ 8)
    (.leaf ⟨3,3,6,3,3⟩ 5))))
theorem tab4LLLL_ok : every (fun p => recompute 8 3 row3 p.1 == p.2) tab4LLLL = true :=
  by decide +kernel
def tab4LLLR : Tree := (.fork 14300 (.fork 14244 (.leaf ⟨3,3,6,3,4⟩ 5)
    (.fork 14299 (.leaf ⟨3,3,6,4,4⟩ 5)
    (.leaf ⟨3,3,7,3,3⟩ 1)))
    (.fork 14619 (.fork 14308 (.leaf ⟨3,3,7,3,4⟩ 1)
    (.leaf ⟨3,3,7,4,4⟩ 1))
    (.fork 14621 (.leaf ⟨3,4,4,3,3⟩ 11)
    (.leaf ⟨3,4,4,3,5⟩ 8))))
theorem tab4LLLR_ok : every (fun p => recompute 8 3 row3 p.1 == p.2) tab4LLLR = true :=
  by decide +kernel
def tab4LLL : Tree := .fork 14236 tab4LLLL tab4LLLR
theorem tab4LLL_ok : every (fun p => recompute 8 3 row3 p.1 == p.2) tab4LLL = true :=
  by rw [tab4LLL, every, Bool.and_eq_true]; exact ⟨tab4LLLL_ok, tab4LLLR_ok⟩
def tab4LLRL : Tree := (.fork 14685 (.fork 14683 (.leaf ⟨3,4,4,4,5⟩ 5)
    (.fork 14684 (.leaf ⟨3,4,5,3,3⟩ 8)
    (.leaf ⟨3,4,5,3,4⟩ 8)))
    (.fork 14747 (.fork 14693 (.leaf ⟨3,4,5,3,5⟩ 6)
    (.leaf ⟨3,4,5,4,5⟩ 4))
    (.fork 14748 (.leaf ⟨3,4,6,3,3⟩ 5)
    (.leaf ⟨3,4,6,3,4⟩ 5))))
theorem tab4LLRL_ok : every (fun p => recompute 8 3 row3 p.1 == p.2) tab4LLRL = true :=
  by decide +kernel
def tab4LLRR : Tree := (.fork 14813 (.fork 14811 (.fork 14757 (.leaf ⟨3,4,6,3,5⟩ 5)
    (.leaf ⟨3,4,6,4,5⟩ 3))
    (.fork 14812 (.leaf ⟨3,4,7,3,3⟩ 1)
    (.leaf ⟨3,4,7,3,4⟩ 1)))
    (.fork 15196 (.fork 14821 (.leaf ⟨3,4,7,3,5⟩ 1)
    (.leaf ⟨3,4,7,4,5⟩ 1))
    (.fork 15198 (.leaf ⟨3,5,5,3,4⟩ 2)
    (.leaf ⟨3,5,5,3,6⟩ 1))))
theorem tab4LLRR_ok : every (fun p => recompute 8 3 row3 p.1 == p.2) tab4LLRR = true :=
  by decide +kernel
def tab4LLR : Tree := .fork 14749 tab4LLRL tab4LLRR
theorem tab4LLR_ok : every (fun p => recompute 8 3 row3 p.1 == p.2) tab4LLR = true :=
  by rw [tab4LLR, every, Bool.and_eq_true]; exact ⟨tab4LLRL_ok, tab4LLRR_ok⟩
def tab4LL : Tree := .fork 14629 tab4LLL tab4LLR
theorem tab4LL_ok : every (fun p => recompute 8 3 row3 p.1 == p.2) tab4LL = true :=
  by rw [tab4LL, every, Bool.and_eq_true]; exact ⟨tab4LLL_ok, tab4LLR_ok⟩
def tab4LRLL : Tree := (.fork 15260 (.fork 15205 (.leaf ⟨3,5,5,4,4⟩ 2)
    (.fork 15206 (.leaf ⟨3,5,5,4,5⟩ 1)
    (.leaf ⟨3,5,5,4,6⟩ 1)))
    (.fork 15268 (.fork 15262 (.leaf ⟨3,5,6,3,4⟩ 1)
    (.leaf ⟨3,5,6,3,6⟩ 1))
    (.fork 15269 (.leaf ⟨3,5,6,4,4⟩ 1)
    (.leaf ⟨3,5,6,4,5⟩ 1))))
theorem tab4LRLL_ok : every (fun p => recompute 8 3 row3 p.1 == p.2) tab4LRLL = true :=
  by decide +kernel
def tab4LRLR : Tree := (.fork 15332 (.fork 15324 (.leaf ⟨3,5,6,4,6⟩ 1)
    (.fork 15326 (.leaf ⟨3,5,7,3,4⟩ 1)
    (.leaf ⟨3,5,7,3,6⟩ 1)))
    (.fork 15334 (.fork 15333 (.leaf ⟨3,5,7,4,4⟩ 1)
    (.leaf ⟨3,5,7,4,5⟩ 1))
    (.fork 15773 (.leaf ⟨3,5,7,4,6⟩ 1)
    (.leaf ⟨3,6,6,3,5⟩ 0))))
theorem tab4LRLR_ok : every (fun p => recompute 8 3 row3 p.1 == p.2) tab4LRLR = true :=
  by decide +kernel
def tab4LRL : Tree := .fork 15270 tab4LRLL tab4LRLR
theorem tab4LRL_ok : every (fun p => recompute 8 3 row3 p.1 == p.2) tab4LRL = true :=
  by rw [tab4LRL, every, Bool.and_eq_true]; exact ⟨tab4LRLL_ok, tab4LRLR_ok⟩
def tab4LRRL : Tree := (.fork 15837 (.fork 15781 (.leaf ⟨3,6,6,3,7⟩ 0)
    (.fork 15783 (.leaf ⟨3,6,6,4,5⟩ 0)
    (.leaf ⟨3,6,6,4,7⟩ 0)))
    (.fork 15845 (.fork 15839 (.leaf ⟨3,6,7,3,5⟩ 0)
    (.leaf ⟨3,6,7,3,7⟩ 0))
    (.fork 15847 (.leaf ⟨3,6,7,4,5⟩ 0)
    (.leaf ⟨3,6,7,4,7⟩ 0))))
theorem tab4LRRL_ok : every (fun p => recompute 8 3 row3 p.1 == p.2) tab4LRRL = true :=
  by decide +kernel
def tab4LRRR : Tree := (.fork 18733 (.fork 18715 (.fork 16358 (.leaf ⟨3,7,7,3,6⟩ 0)
    (.leaf ⟨3,7,7,4,6⟩ 0))
    (.fork 18717 (.leaf ⟨4,4,4,3,3⟩ 5)
    (.leaf ⟨4,4,4,3,5⟩ 3)))
    (.fork 18781 (.fork 18779 (.leaf ⟨4,4,4,5,5⟩ 0)
    (.leaf ⟨4,4,5,3,3⟩ 3))
    (.fork 18797 (.leaf ⟨4,4,5,3,5⟩ 2)
    (.leaf ⟨4,4,5,5,5⟩ 0))))
theorem tab4LRRR_ok : every (fun p => recompute 8 3 row3 p.1 == p.2) tab4LRRR = true :=
  by decide +kernel
def tab4LRR : Tree := .fork 16350 tab4LRRL tab4LRRR
theorem tab4LRR_ok : every (fun p => recompute 8 3 row3 p.1 == p.2) tab4LRR = true :=
  by rw [tab4LRR, every, Bool.and_eq_true]; exact ⟨tab4LRRL_ok, tab4LRRR_ok⟩
def tab4LR : Tree := .fork 15775 tab4LRL tab4LRR
theorem tab4LR_ok : every (fun p => recompute 8 3 row3 p.1 == p.2) tab4LR = true :=
  by rw [tab4LR, every, Bool.and_eq_true]; exact ⟨tab4LRL_ok, tab4LRR_ok⟩
def tab4L : Tree := .fork 15204 tab4LL tab4LR
theorem tab4L_ok : every (fun p => recompute 8 3 row3 p.1 == p.2) tab4L = true :=
  by rw [tab4L, every, Bool.and_eq_true]; exact ⟨tab4LL_ok, tab4LR_ok⟩
def tab4RLLL : Tree := (.fork 18907 (.fork 18845 (.leaf ⟨4,4,6,3,3⟩ 2)
    (.fork 18861 (.leaf ⟨4,4,6,3,5⟩ 2)
    (.leaf ⟨4,4,6,5,5⟩ 0)))
    (.fork 18925 (.fork 18909 (.leaf ⟨4,4,7,3,3⟩ 1)
    (.leaf ⟨4,4,7,3,5⟩ 1))
    (.fork 19292 (.leaf ⟨4,4,7,5,5⟩ 0)
    (.leaf ⟨4,5,5,3,4⟩ 0))))
theorem tab4RLLL_ok : every (fun p => recompute 8 3 row3 p.1 == p.2) tab4RLLL = true :=
  by decide +kernel
def tab4RLLR : Tree := (.fork 19356 (.fork 19294 (.leaf ⟨4,5,5,3,5⟩ 0)
    (.fork 19310 (.leaf ⟨4,5,5,3,6⟩ 0)
    (.leaf ⟨4,5,5,5,6⟩ 0)))
    (.fork 19358 (.fork 19357 (.leaf ⟨4,5,6,3,4⟩ 0)
    (.leaf ⟨4,5,6,3,5⟩ 0))
    (.fork 19374 (.leaf ⟨4,5,6,3,6⟩ 0)
    (.leaf ⟨4,5,6,5,6⟩ 0))))
theorem tab4RLLR_ok : every (fun p => recompute 8 3 row3 p.1 == p.2) tab4RLLR = true :=
  by decide +kernel
def tab4RLL : Tree := .fork 19293 tab4RLLL tab4RLLR
theorem tab4RLL_ok : every (fun p => recompute 8 3 row3 p.1 == p.2) tab4RLL = true :=
  by rw [tab4RLL, every, Bool.and_eq_true]; exact ⟨tab4RLLL_ok, tab4RLLR_ok⟩
def tab4RLRL : Tree := (.fork 19438 (.fork 19421 (.leaf ⟨4,5,7,3,4⟩ 0)
    (.fork 19422 (.leaf ⟨4,5,7,3,5⟩ 0)
    (.leaf ⟨4,5,7,3,6⟩ 0)))
    (.fork 19871 (.fork 19869 (.leaf ⟨4,5,7,5,6⟩ 0)
    (.leaf ⟨4,6,6,3,5⟩ 0))
    (.fork 19885 (.leaf ⟨4,6,6,3,7⟩ 0)
    (.leaf ⟨4,6,6,5,5⟩ 0))))
theorem tab4RLRL_ok : every (fun p => recompute 8 3 row3 p.1 == p.2) tab4RLRL = true :=
  by decide +kernel
def tab4RLRR : Tree := (.fork 19949 (.fork 19933 (.fork 19887 (.leaf ⟨4,6,6,5,6⟩ 0)
    (.leaf ⟨4,6,6,5,7⟩ 0))
    (.fork 19935 (.leaf ⟨4,6,7,3,5⟩ 0)
    (.leaf ⟨4,6,7,3,7⟩ 0)))
    (.fork 19951 (.fork 19950 (.leaf ⟨4,6,7,5,5⟩ 0)
    (.leaf ⟨4,6,7,5,6⟩ 0))
    (.fork 20446 (.leaf ⟨4,6,7,5,7⟩ 0)
    (.leaf ⟨4,7,7,3,6⟩ 0))))
theorem tab4RLRR_ok : every (fun p => recompute 8 3 row3 p.1 == p.2) tab4RLRR = true :=
  by decide +kernel
def tab4RLR : Tree := .fork 19886 tab4RLRL tab4RLRR
theorem tab4RLR_ok : every (fun p => recompute 8 3 row3 p.1 == p.2) tab4RLR = true :=
  by rw [tab4RLR, every, Bool.and_eq_true]; exact ⟨tab4RLRL_ok, tab4RLRR_ok⟩
def tab4RL : Tree := .fork 19420 tab4RLL tab4RLR
theorem tab4RL_ok : every (fun p => recompute 8 3 row3 p.1 == p.2) tab4RL = true :=
  by rw [tab4RL, every, Bool.and_eq_true]; exact ⟨tab4RLL_ok, tab4RLR_ok⟩
def tab4RRLL : Tree := (.fork 23414 (.fork 23396 (.leaf ⟨4,7,7,5,6⟩ 0)
    (.fork 23398 (.leaf ⟨5,5,5,4,4⟩ 0)
    (.leaf ⟨5,5,5,4,6⟩ 0)))
    (.fork 23462 (.fork 23460 (.leaf ⟨5,5,5,6,6⟩ 0)
    (.leaf ⟨5,5,6,4,4⟩ 0))
    (.fork 23478 (.leaf ⟨5,5,6,4,6⟩ 0)
    (.leaf ⟨5,5,6,6,6⟩ 0))))
theorem tab4RRLL_ok : every (fun p => recompute 8 3 row3 p.1 == p.2) tab4RRLL = true :=
  by decide +kernel
def tab4RRLR : Tree := (.fork 23974 (.fork 23542 (.fork 23526 (.leaf ⟨5,5,7,4,4⟩ 0)
    (.leaf ⟨5,5,7,4,6⟩ 0))
    (.fork 23973 (.leaf ⟨5,5,7,6,6⟩ 0)
    (.leaf ⟨5,6,6,4,5⟩ 0)))
    (.fork 23991 (.fork 23975 (.leaf ⟨5,6,6,4,6⟩ 0)
    (.leaf ⟨5,6,6,4,7⟩ 0))
    (.fork 24037 (.leaf ⟨5,6,6,6,7⟩ 0)
    (.leaf ⟨5,6,7,4,5⟩ 0))))
theorem tab4RRLR_ok : every (fun p => recompute 8 3 row3 p.1 == p.2) tab4RRLR = true :=
  by decide +kernel
def tab4RRL : Tree := .fork 23524 tab4RRLL tab4RRLR
theorem tab4RRL_ok : every (fun p => recompute 8 3 row3 p.1 == p.2) tab4RRL = true :=
  by rw [tab4RRL, every, Bool.and_eq_true]; exact ⟨tab4RRLL_ok, tab4RRLR_ok⟩
def tab4RRRL : Tree := (.fork 24550 (.fork 24039 (.leaf ⟨5,6,7,4,6⟩ 0)
    (.fork 24055 (.leaf ⟨5,6,7,4,7⟩ 0)
    (.leaf ⟨5,6,7,6,7⟩ 0)))
    (.fork 24567 (.fork 24566 (.leaf ⟨5,7,7,4,6⟩ 0)
    (.leaf ⟨5,7,7,6,6⟩ 0))
    (.fork 28077 (.leaf ⟨5,7,7,6,7⟩ 0)
    (.leaf ⟨6,6,6,5,5⟩ 0))))
theorem tab4RRRL_ok : every (fun p => recompute 8 3 row3 p.1 == p.2) tab4RRRL = true :=
  by decide +kernel
def tab4RRRR : Tree := (.fork 28159 (.fork 28141 (.fork 28095 (.leaf ⟨6,6,6,5,7⟩ 0)
    (.leaf ⟨6,6,6,7,7⟩ 0))
    (.fork 28143 (.leaf ⟨6,6,7,5,5⟩ 0)
    (.leaf ⟨6,6,7,5,7⟩ 0)))
    (.fork 28655 (.fork 28654 (.leaf ⟨6,6,7,7,7⟩ 0)
    (.leaf ⟨6,7,7,5,6⟩ 0))
    (.fork 32758 (.leaf ⟨6,7,7,5,7⟩ 0)
    (.leaf ⟨7,7,7,6,6⟩ 0))))
theorem tab4RRRR_ok : every (fun p => recompute 8 3 row3 p.1 == p.2) tab4RRRR = true :=
  by decide +kernel
def tab4RRR : Tree := .fork 28079 tab4RRRL tab4RRRR
theorem tab4RRR_ok : every (fun p => recompute 8 3 row3 p.1 == p.2) tab4RRR = true :=
  by rw [tab4RRR, every, Bool.and_eq_true]; exact ⟨tab4RRRL_ok, tab4RRRR_ok⟩
def tab4RR : Tree := .fork 24038 tab4RRL tab4RRR
theorem tab4RR_ok : every (fun p => recompute 8 3 row3 p.1 == p.2) tab4RR = true :=
  by rw [tab4RR, every, Bool.and_eq_true]; exact ⟨tab4RRL_ok, tab4RRR_ok⟩
def tab4R : Tree := .fork 20462 tab4RL tab4RR
theorem tab4R_ok : every (fun p => recompute 8 3 row3 p.1 == p.2) tab4R = true :=
  by rw [tab4R, every, Bool.and_eq_true]; exact ⟨tab4RL_ok, tab4RR_ok⟩
def tab4 : Tree := .fork 18843 tab4L tab4R
theorem tab4_ok : every (fun p => recompute 8 3 row3 p.1 == p.2) tab4 = true :=
  by rw [tab4, every, Bool.and_eq_true]; exact ⟨tab4L_ok, tab4R_ok⟩
def row4 := readRow 8 4 tab4
theorem row4_ok : row4 = cap 8 4 :=
  check_row 8 3 row3 row3_ok tab4 tab4_ok
def tab5LLLLL : Tree := (.fork 9555 (.fork 9499 (.leaf ⟨2,2,4,2,3⟩ 26)
    (.leaf ⟨2,2,4,3,3⟩ 22))
    (.fork 9563 (.leaf ⟨2,2,5,2,3⟩ 16)
    (.fork 9619 (.leaf ⟨2,2,5,3,3⟩ 16)
    (.leaf ⟨2,2,6,2,3⟩ 6))))
theorem tab5LLLLL_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5LLLLL = true :=
  by decide +kernel
def tab5LLLLR : Tree := (.fork 9691 (.fork 9683 (.leaf ⟨2,2,6,3,3⟩ 6)
    (.leaf ⟨2,2,7,2,3⟩ 1))
    (.fork 10002 (.leaf ⟨2,2,7,3,3⟩ 1)
    (.fork 10003 (.leaf ⟨2,3,4,2,2⟩ 22)
    (.leaf ⟨2,3,4,2,3⟩ 22))))
theorem tab5LLLLR_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5LLLLR = true :=
  by decide +kernel
def tab5LLLL : Tree := .fork 9627 tab5LLLLL tab5LLLLR
theorem tab5LLLL_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5LLLL = true :=
  by rw [tab5LLLL, every, Bool.and_eq_true]; exact ⟨tab5LLLLL_ok, tab5LLLLR_ok⟩
def tab5LLLRL : Tree := (.fork 10066 (.fork 10012 (.leaf ⟨2,3,4,2,4⟩ 19)
    (.leaf ⟨2,3,4,3,4⟩ 16))
    (.fork 10067 (.leaf ⟨2,3,5,2,2⟩ 16)
    (.fork 10068 (.leaf ⟨2,3,5,2,3⟩ 16)
    (.leaf ⟨2,3,5,2,4⟩ 16))))
theorem tab5LLLRL_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5LLLRL = true :=
  by decide +kernel
def tab5LLLRR : Tree := (.fork 10132 (.fork 10130 (.leaf ⟨2,3,5,3,4⟩ 13)
    (.fork 10131 (.leaf ⟨2,3,6,2,2⟩ 6)
    (.leaf ⟨2,3,6,2,3⟩ 6)))
    (.fork 10140 (.leaf ⟨2,3,6,2,4⟩ 6)
    (.fork 10194 (.leaf ⟨2,3,6,3,4⟩ 6)
    (.leaf ⟨2,3,7,2,2⟩ 1))))
theorem tab5LLLRR_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5LLLRR = true :=
  by decide +kernel
def tab5LLLR : Tree := .fork 10076 tab5LLLRL tab5LLLRR
theorem tab5LLLR_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5LLLR = true :=
  by rw [tab5LLLR, every, Bool.and_eq_true]; exact ⟨tab5LLLRL_ok, tab5LLLRR_ok⟩
def tab5LLL : Tree := .fork 10004 tab5LLLL tab5LLLR
theorem tab5LLL_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5LLL = true :=
  by rw [tab5LLL, every, Bool.and_eq_true]; exact ⟨tab5LLLL_ok, tab5LLLR_ok⟩
def tab5LLRLL : Tree := (.fork 10204 (.fork 10196 (.leaf ⟨2,3,7,2,3⟩ 1)
    (.leaf ⟨2,3,7,2,4⟩ 1))
    (.fork 10515 (.leaf ⟨2,3,7,3,4⟩ 1)
    (.fork 10517 (.leaf ⟨2,4,4,2,3⟩ 10)
    (.leaf ⟨2,4,4,2,5⟩ 7))))
theorem tab5LLRLL_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5LLRLL = true :=
  by decide +kernel
def tab5LLRLR : Tree := (.fork 10579 (.fork 10524 (.leaf ⟨2,4,4,3,3⟩ 10)
    (.fork 10525 (.leaf ⟨2,4,4,3,4⟩ 8)
    (.leaf ⟨2,4,4,3,5⟩ 7)))
    (.fork 10581 (.leaf ⟨2,4,5,2,3⟩ 7)
    (.fork 10587 (.leaf ⟨2,4,5,2,5⟩ 6)
    (.leaf ⟨2,4,5,3,3⟩ 7))))
theorem tab5LLRLR_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5LLRLR = true :=
  by decide +kernel
def tab5LLRL : Tree := .fork 10523 tab5LLRLL tab5LLRLR
theorem tab5LLRL_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5LLRL = true :=
  by rw [tab5LLRL, every, Bool.and_eq_true]; exact ⟨tab5LLRLL_ok, tab5LLRLR_ok⟩
def tab5LLRRL : Tree := (.fork 10643 (.fork 10589 (.leaf ⟨2,4,5,3,4⟩ 7)
    (.leaf ⟨2,4,5,3,5⟩ 6))
    (.fork 10645 (.leaf ⟨2,4,6,2,3⟩ 6)
    (.fork 10651 (.leaf ⟨2,4,6,2,5⟩ 6)
    (.leaf ⟨2,4,6,3,3⟩ 6))))
theorem tab5LLRRL_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5LLRRL = true :=
  by decide +kernel
def tab5LLRRR : Tree := (.fork 10709 (.fork 10653 (.leaf ⟨2,4,6,3,4⟩ 6)
    (.fork 10707 (.leaf ⟨2,4,6,3,5⟩ 6)
    (.leaf ⟨2,4,7,2,3⟩ 1)))
    (.fork 10715 (.leaf ⟨2,4,7,2,5⟩ 1)
    (.fork 10716 (.leaf ⟨2,4,7,3,3⟩ 1)
    (.leaf ⟨2,4,7,3,4⟩ 1))))
theorem tab5LLRRR_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5LLRRR = true :=
  by decide +kernel
def tab5LLRR : Tree := .fork 10652 tab5LLRRL tab5LLRRR
theorem tab5LLRR_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5LLRR = true :=
  by rw [tab5LLRR, every, Bool.and_eq_true]; exact ⟨tab5LLRRL_ok, tab5LLRRR_ok⟩
def tab5LLR : Tree := .fork 10588 tab5LLRL tab5LLRR
theorem tab5LLR_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5LLR = true :=
  by rw [tab5LLR, every, Bool.and_eq_true]; exact ⟨tab5LLRL_ok, tab5LLRR_ok⟩
def tab5LL : Tree := .fork 10195 tab5LLL tab5LLR
theorem tab5LL_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5LL = true :=
  by rw [tab5LL, every, Bool.and_eq_true]; exact ⟨tab5LLL_ok, tab5LLR_ok⟩
def tab5LRLLL : Tree := (.fork 11094 (.fork 11092 (.leaf ⟨2,4,7,3,5⟩ 1)
    (.leaf ⟨2,5,5,2,4⟩ 1))
    (.fork 11100 (.leaf ⟨2,5,5,2,6⟩ 1)
    (.fork 11102 (.leaf ⟨2,5,5,3,4⟩ 1)
    (.leaf ⟨2,5,5,3,6⟩ 1))))
theorem tab5LRLLL_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5LRLLL = true :=
  by decide +kernel
def tab5LRLLR : Tree := (.fork 11164 (.fork 11158 (.leaf ⟨2,5,6,2,4⟩ 1)
    (.leaf ⟨2,5,6,2,6⟩ 1))
    (.fork 11166 (.leaf ⟨2,5,6,3,4⟩ 1)
    (.fork 11220 (.leaf ⟨2,5,6,3,6⟩ 1)
    (.leaf ⟨2,5,7,2,4⟩ 1))))
theorem tab5LRLLR_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5LRLLR = true :=
  by decide +kernel
def tab5LRLL : Tree := .fork 11156 tab5LRLLL tab5LRLLR
theorem tab5LRLL_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5LRLL = true :=
  by rw [tab5LRLL, every, Bool.and_eq_true]; exact ⟨tab5LRLLL_ok, tab5LRLLR_ok⟩
def tab5LRLRL : Tree := (.fork 11230 (.fork 11228 (.leaf ⟨2,5,7,2,6⟩ 1)
    (.leaf ⟨2,5,7,3,4⟩ 1))
    (.fork 11669 (.leaf ⟨2,5,7,3,6⟩ 1)
    (.fork 11671 (.leaf ⟨2,6,6,2,5⟩ 0)
    (.leaf ⟨2,6,6,2,7⟩ 0))))
theorem tab5LRLRL_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5LRLRL = true :=
  by decide +kernel
def tab5LRLRR : Tree := (.fork 11741 (.fork 11679 (.leaf ⟨2,6,6,3,5⟩ 0)
    (.fork 11733 (.leaf ⟨2,6,6,3,7⟩ 0)
    (.leaf ⟨2,6,7,2,5⟩ 0)))
    (.fork 12246 (.leaf ⟨2,6,7,3,5⟩ 0)
    (.fork 12254 (.leaf ⟨2,7,7,2,6⟩ 0)
    (.leaf ⟨2,7,7,3,6⟩ 0))))
theorem tab5LRLRR_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5LRLRR = true :=
  by decide +kernel
def tab5LRLR : Tree := .fork 11677 tab5LRLRL tab5LRLRR
theorem tab5LRLR_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5LRLR = true :=
  by rw [tab5LRLR, every, Bool.and_eq_true]; exact ⟨tab5LRLRL_ok, tab5LRLRR_ok⟩
def tab5LRL : Tree := .fork 11222 tab5LRLL tab5LRLR
theorem tab5LRL_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5LRL = true :=
  by rw [tab5LRL, every, Bool.and_eq_true]; exact ⟨tab5LRLL_ok, tab5LRLR_ok⟩
def tab5LRRLL : Tree := (.fork 14116 (.fork 14100 (.leaf ⟨3,3,4,2,2⟩ 13)
    (.leaf ⟨3,3,4,2,4⟩ 11))
    (.fork 14162 (.leaf ⟨3,3,4,4,4⟩ 4)
    (.fork 14164 (.leaf ⟨3,3,5,2,2⟩ 10)
    (.leaf ⟨3,3,5,2,4⟩ 10))))
theorem tab5LRRLL_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5LRRLL = true :=
  by decide +kernel
def tab5LRRLR : Tree := (.fork 14244 (.fork 14226 (.leaf ⟨3,3,5,4,4⟩ 4)
    (.fork 14228 (.leaf ⟨3,3,6,2,2⟩ 6)
    (.leaf ⟨3,3,6,2,4⟩ 6)))
    (.fork 14290 (.leaf ⟨3,3,6,4,4⟩ 3)
    (.fork 14292 (.leaf ⟨3,3,7,2,2⟩ 1)
    (.leaf ⟨3,3,7,2,4⟩ 1))))
theorem tab5LRRLR_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5LRRLR = true :=
  by decide +kernel
def tab5LRRL : Tree := .fork 14180 tab5LRRLL tab5LRRLR
theorem tab5LRRL_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5LRRL = true :=
  by rw [tab5LRRL, every, Bool.and_eq_true]; exact ⟨tab5LRRLL_ok, tab5LRRLR_ok⟩
def tab5LRRRL : Tree := (.fork 14612 (.fork 14611 (.leaf ⟨3,3,7,4,4⟩ 1)
    (.leaf ⟨3,4,4,2,3⟩ 5))
    (.fork 14613 (.leaf ⟨3,4,4,2,4⟩ 4)
    (.fork 14629 (.leaf ⟨3,4,4,2,5⟩ 4)
    (.leaf ⟨3,4,4,4,5⟩ 1))))
theorem tab5LRRRL_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5LRRRL = true :=
  by decide +kernel
def tab5LRRRR : Tree := (.fork 14693 (.fork 14676 (.leaf ⟨3,4,5,2,3⟩ 4)
    (.fork 14677 (.leaf ⟨3,4,5,2,4⟩ 4)
    (.leaf ⟨3,4,5,2,5⟩ 3)))
    (.fork 14739 (.leaf ⟨3,4,5,4,5⟩ 1)
    (.fork 14740 (.leaf ⟨3,4,6,2,3⟩ 3)
    (.leaf ⟨3,4,6,2,4⟩ 3))))
theorem tab5LRRRR_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5LRRRR = true :=
  by decide +kernel
def tab5LRRR : Tree := .fork 14675 tab5LRRRL tab5LRRRR
theorem tab5LRRR_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5LRRR = true :=
  by rw [tab5LRRR, every, Bool.and_eq_true]; exact ⟨tab5LRRRL_ok, tab5LRRRR_ok⟩
def tab5LRR : Tree := .fork 14308 tab5LRRL tab5LRRR
theorem tab5LRR_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5LRR = true :=
  by rw [tab5LRR, every, Bool.and_eq_true]; exact ⟨tab5LRRL_ok, tab5LRRR_ok⟩
def tab5LR : Tree := .fork 14098 tab5LRL tab5LRR
theorem tab5LR_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5LR = true :=
  by rw [tab5LR, every, Bool.and_eq_true]; exact ⟨tab5LRL_ok, tab5LRR_ok⟩
def tab5L : Tree := .fork 10717 tab5LL tab5LR
theorem tab5L_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5L = true :=
  by rw [tab5L, every, Bool.and_eq_true]; exact ⟨tab5LL_ok, tab5LR_ok⟩
def tab5RLLLL : Tree := (.fork 14803 (.fork 14757 (.leaf ⟨3,4,6,2,5⟩ 3)
    (.leaf ⟨3,4,6,4,5⟩ 1))
    (.fork 14804 (.leaf ⟨3,4,7,2,3⟩ 1)
    (.fork 14805 (.leaf ⟨3,4,7,2,4⟩ 1)
    (.leaf ⟨3,4,7,2,5⟩ 1))))
theorem tab5RLLLL_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5RLLLL = true :=
  by decide +kernel
def tab5RLLLR : Tree := (.fork 15190 (.fork 15188 (.leaf ⟨3,4,7,4,5⟩ 1)
    (.leaf ⟨3,5,5,2,4⟩ 1))
    (.fork 15204 (.leaf ⟨3,5,5,2,6⟩ 1)
    (.fork 15205 (.leaf ⟨3,5,5,4,4⟩ 1)
    (.leaf ⟨3,5,5,4,5⟩ 1))))
theorem tab5RLLLR_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5RLLLR = true :=
  by decide +kernel
def tab5RLLL : Tree := .fork 14821 tab5RLLLL tab5RLLLR
theorem tab5RLLL_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5RLLL = true :=
  by rw [tab5RLLL, every, Bool.and_eq_true]; exact ⟨tab5RLLLL_ok, tab5RLLLR_ok⟩
def tab5RLLRL : Tree := (.fork 15254 (.fork 15252 (.leaf ⟨3,5,5,4,6⟩ 1)
    (.leaf ⟨3,5,6,2,4⟩ 1))
    (.fork 15268 (.leaf ⟨3,5,6,2,6⟩ 1)
    (.fork 15269 (.leaf ⟨3,5,6,4,4⟩ 1)
    (.leaf ⟨3,5,6,4,5⟩ 1))))
theorem tab5RLLRL_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5RLLRL = true :=
  by decide +kernel
def tab5RLLRR : Tree := (.fork 15332 (.fork 15316 (.leaf ⟨3,5,6,4,6⟩ 1)
    (.fork 15318 (.leaf ⟨3,5,7,2,4⟩ 1)
    (.leaf ⟨3,5,7,2,6⟩ 1)))
    (.fork 15333 (.leaf ⟨3,5,7,4,4⟩ 1)
    (.fork 15334 (.leaf ⟨3,5,7,4,5⟩ 1)
    (.leaf ⟨3,5,7,4,6⟩ 1))))
theorem tab5RLLRR_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5RLLRR = true :=
  by decide +kernel
def tab5RLLR : Tree := .fork 15270 tab5RLLRL tab5RLLRR
theorem tab5RLLR_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5RLLR = true :=
  by rw [tab5RLLR, every, Bool.and_eq_true]; exact ⟨tab5RLLRL_ok, tab5RLLRR_ok⟩
def tab5RLL : Tree := .fork 15206 tab5RLLL tab5RLLR
theorem tab5RLL_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5RLL = true :=
  by rw [tab5RLL, every, Bool.and_eq_true]; exact ⟨tab5RLLL_ok, tab5RLLR_ok⟩
def tab5RLRLL : Tree := (.fork 15781 (.fork 15767 (.leaf ⟨3,6,6,2,5⟩ 0)
    (.leaf ⟨3,6,6,2,7⟩ 0))
    (.fork 15783 (.leaf ⟨3,6,6,4,5⟩ 0)
    (.fork 15829 (.leaf ⟨3,6,6,4,7⟩ 0)
    (.leaf ⟨3,6,7,2,5⟩ 0))))
theorem tab5RLRLL_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5RLRLL = true :=
  by decide +kernel
def tab5RLRLR : Tree := (.fork 18715 (.fork 16342 (.leaf ⟨3,6,7,4,5⟩ 0)
    (.fork 16358 (.leaf ⟨3,7,7,2,6⟩ 0)
    (.leaf ⟨3,7,7,4,6⟩ 0)))
    (.fork 18717 (.leaf ⟨4,4,4,3,3⟩ 0)
    (.fork 18733 (.leaf ⟨4,4,4,3,5⟩ 0)
    (.leaf ⟨4,4,4,5,5⟩ 0))))
theorem tab5RLRLR_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5RLRLR = true :=
  by decide +kernel
def tab5RLRL : Tree := .fork 15845 tab5RLRLL tab5RLRLR
theorem tab5RLRL_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5RLRL = true :=
  by rw [tab5RLRL, every, Bool.and_eq_true]; exact ⟨tab5RLRLL_ok, tab5RLRLR_ok⟩
def tab5RLRRL : Tree := (.fork 18797 (.fork 18781 (.leaf ⟨4,4,5,3,3⟩ 0)
    (.leaf ⟨4,4,5,3,5⟩ 0))
    (.fork 18843 (.leaf ⟨4,4,5,5,5⟩ 0)
    (.fork 18845 (.leaf ⟨4,4,6,3,3⟩ 0)
    (.leaf ⟨4,4,6,3,5⟩ 0))))
theorem tab5RLRRL_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5RLRRL = true :=
  by decide +kernel
def tab5RLRRR : Tree := (.fork 18925 (.fork 18907 (.leaf ⟨4,4,6,5,5⟩ 0)
    (.fork 18909 (.leaf ⟨4,4,7,3,3⟩ 0)
    (.leaf ⟨4,4,7,3,5⟩ 0)))
    (.fork 19292 (.leaf ⟨4,4,7,5,5⟩ 0)
    (.fork 19293 (.leaf ⟨4,5,5,3,4⟩ 0)
    (.leaf ⟨4,5,5,3,5⟩ 0))))
theorem tab5RLRRR_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5RLRRR = true :=
  by decide +kernel
def tab5RLRR : Tree := .fork 18861 tab5RLRRL tab5RLRRR
theorem tab5RLRR_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5RLRR = true :=
  by rw [tab5RLRR, every, Bool.and_eq_true]; exact ⟨tab5RLRRL_ok, tab5RLRRR_ok⟩
def tab5RLR : Tree := .fork 18779 tab5RLRL tab5RLRR
theorem tab5RLR_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5RLR = true :=
  by rw [tab5RLR, every, Bool.and_eq_true]; exact ⟨tab5RLRL_ok, tab5RLRR_ok⟩
def tab5RL : Tree := .fork 15765 tab5RLL tab5RLR
theorem tab5RL_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5RL = true :=
  by rw [tab5RL, every, Bool.and_eq_true]; exact ⟨tab5RLL_ok, tab5RLR_ok⟩
def tab5RRLLL : Tree := (.fork 19356 (.fork 19310 (.leaf ⟨4,5,5,3,6⟩ 0)
    (.leaf ⟨4,5,5,5,6⟩ 0))
    (.fork 19357 (.leaf ⟨4,5,6,3,4⟩ 0)
    (.fork 19358 (.leaf ⟨4,5,6,3,5⟩ 0)
    (.leaf ⟨4,5,6,3,6⟩ 0))))
theorem tab5RRLLL_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5RRLLL = true :=
  by decide +kernel
def tab5RRLLR : Tree := (.fork 19421 (.fork 19420 (.leaf ⟨4,5,6,5,6⟩ 0)
    (.leaf ⟨4,5,7,3,4⟩ 0))
    (.fork 19422 (.leaf ⟨4,5,7,3,5⟩ 0)
    (.fork 19438 (.leaf ⟨4,5,7,3,6⟩ 0)
    (.leaf ⟨4,5,7,5,6⟩ 0))))
theorem tab5RRLLR_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5RRLLR = true :=
  by decide +kernel
def tab5RRLL : Tree := .fork 19374 tab5RRLLL tab5RRLLR
theorem tab5RRLL_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5RRLL = true :=
  by rw [tab5RRLL, every, Bool.and_eq_true]; exact ⟨tab5RRLLL_ok, tab5RRLLR_ok⟩
def tab5RRLRL : Tree := (.fork 19885 (.fork 19871 (.leaf ⟨4,6,6,3,5⟩ 0)
    (.leaf ⟨4,6,6,3,7⟩ 0))
    (.fork 19886 (.leaf ⟨4,6,6,5,5⟩ 0)
    (.fork 19887 (.leaf ⟨4,6,6,5,6⟩ 0)
    (.leaf ⟨4,6,6,5,7⟩ 0))))
theorem tab5RRLRL_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5RRLRL = true :=
  by decide +kernel
def tab5RRLRR : Tree := (.fork 20446 (.fork 19949 (.leaf ⟨4,6,7,3,5⟩ 0)
    (.fork 19950 (.leaf ⟨4,6,7,5,5⟩ 0)
    (.leaf ⟨4,6,7,5,6⟩ 0)))
    (.fork 20462 (.leaf ⟨4,7,7,3,6⟩ 0)
    (.fork 23396 (.leaf ⟨4,7,7,5,6⟩ 0)
    (.leaf ⟨5,5,5,4,4⟩ 0))))
theorem tab5RRLRR_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5RRLRR = true :=
  by decide +kernel
def tab5RRLR : Tree := .fork 19933 tab5RRLRL tab5RRLRR
theorem tab5RRLR_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5RRLR = true :=
  by rw [tab5RRLR, every, Bool.and_eq_true]; exact ⟨tab5RRLRL_ok, tab5RRLRR_ok⟩
def tab5RRL : Tree := .fork 19869 tab5RRLL tab5RRLR
theorem tab5RRL_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5RRL = true :=
  by rw [tab5RRL, every, Bool.and_eq_true]; exact ⟨tab5RRLL_ok, tab5RRLR_ok⟩
def tab5RRRLL : Tree := (.fork 23460 (.fork 23414 (.leaf ⟨5,5,5,4,6⟩ 0)
    (.leaf ⟨5,5,5,6,6⟩ 0))
    (.fork 23462 (.leaf ⟨5,5,6,4,4⟩ 0)
    (.fork 23478 (.leaf ⟨5,5,6,4,6⟩ 0)
    (.leaf ⟨5,5,6,6,6⟩ 0))))
theorem tab5RRRLL_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5RRRLL = true :=
  by decide +kernel
def tab5RRRLR : Tree := (.fork 23973 (.fork 23526 (.leaf ⟨5,5,7,4,4⟩ 0)
    (.fork 23542 (.leaf ⟨5,5,7,4,6⟩ 0)
    (.leaf ⟨5,5,7,6,6⟩ 0)))
    (.fork 23974 (.leaf ⟨5,6,6,4,5⟩ 0)
    (.fork 23975 (.leaf ⟨5,6,6,4,6⟩ 0)
    (.leaf ⟨5,6,6,4,7⟩ 0))))
theorem tab5RRRLR_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5RRRLR = true :=
  by decide +kernel
def tab5RRRL : Tree := .fork 23524 tab5RRRLL tab5RRRLR
theorem tab5RRRL_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5RRRL = true :=
  by rw [tab5RRRL, every, Bool.and_eq_true]; exact ⟨tab5RRRLL_ok, tab5RRRLR_ok⟩
def tab5RRRRL : Tree := (.fork 24038 (.fork 24037 (.leaf ⟨5,6,6,6,7⟩ 0)
    (.leaf ⟨5,6,7,4,5⟩ 0))
    (.fork 24550 (.leaf ⟨5,6,7,4,6⟩ 0)
    (.fork 24566 (.leaf ⟨5,7,7,4,6⟩ 0)
    (.leaf ⟨5,7,7,6,6⟩ 0))))
theorem tab5RRRRL_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5RRRRL = true :=
  by decide +kernel
def tab5RRRRR : Tree := (.fork 28141 (.fork 28079 (.leaf ⟨6,6,6,5,5⟩ 0)
    (.fork 28095 (.leaf ⟨6,6,6,5,7⟩ 0)
    (.leaf ⟨6,6,6,7,7⟩ 0)))
    (.fork 28654 (.leaf ⟨6,6,7,5,5⟩ 0)
    (.fork 32758 (.leaf ⟨6,7,7,5,6⟩ 0)
    (.leaf ⟨7,7,7,6,6⟩ 0))))
theorem tab5RRRRR_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5RRRRR = true :=
  by decide +kernel
def tab5RRRR : Tree := .fork 28077 tab5RRRRL tab5RRRRR
theorem tab5RRRR_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5RRRR = true :=
  by rw [tab5RRRR, every, Bool.and_eq_true]; exact ⟨tab5RRRRL_ok, tab5RRRRR_ok⟩
def tab5RRR : Tree := .fork 23991 tab5RRRL tab5RRRR
theorem tab5RRR_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5RRR = true :=
  by rw [tab5RRR, every, Bool.and_eq_true]; exact ⟨tab5RRRL_ok, tab5RRRR_ok⟩
def tab5RR : Tree := .fork 23398 tab5RRL tab5RRR
theorem tab5RR_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5RR = true :=
  by rw [tab5RR, every, Bool.and_eq_true]; exact ⟨tab5RRL_ok, tab5RRR_ok⟩
def tab5R : Tree := .fork 19294 tab5RL tab5RR
theorem tab5R_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5R = true :=
  by rw [tab5R, every, Bool.and_eq_true]; exact ⟨tab5RL_ok, tab5RR_ok⟩
def tab5 : Tree := .fork 14741 tab5L tab5R
theorem tab5_ok : every (fun p => recompute 8 4 row4 p.1 == p.2) tab5 = true :=
  by rw [tab5, every, Bool.and_eq_true]; exact ⟨tab5L_ok, tab5R_ok⟩
def row5 := readRow 8 5 tab5
theorem row5_ok : row5 = cap 8 5 :=
  check_row 8 4 row4 row4_ok tab5 tab5_ok
def tab6LLLL : Tree := (.fork 5515 (.fork 5451 (.fork 5395 (.leaf ⟨1,2,4,1,3⟩ 42)
    (.leaf ⟨1,2,4,2,3⟩ 38))
    (.fork 5459 (.leaf ⟨1,2,5,1,3⟩ 22)
    (.leaf ⟨1,2,5,2,3⟩ 22)))
    (.fork 5836 (.fork 5523 (.leaf ⟨1,2,6,1,3⟩ 7)
    (.leaf ⟨1,2,6,2,3⟩ 7))
    (.fork 5844 (.leaf ⟨1,3,3,1,4⟩ 26)
    (.leaf ⟨1,3,3,2,4⟩ 26))))
theorem tab6LLLL_ok : every (fun p => recompute 8 5 row5 p.1 == p.2) tab6LLLL = true :=
  by decide +kernel
def tab6LLLR : Tree := (.fork 5908 (.fork 5906 (.fork 5900 (.leaf ⟨1,3,4,1,2⟩ 26)
    (.leaf ⟨1,3,4,1,4⟩ 23))
    (.fork 5907 (.leaf ⟨1,3,4,2,2⟩ 26)
    (.leaf ⟨1,3,4,2,3⟩ 26)))
    (.fork 5964 (.fork 5962 (.leaf ⟨1,3,4,2,4⟩ 23)
    (.leaf ⟨1,3,5,1,2⟩ 22))
    (.fork 5970 (.leaf ⟨1,3,5,1,4⟩ 22)
    (.fork 5971 (.leaf ⟨1,3,5,2,2⟩ 22)
    (.leaf ⟨1,3,5,2,3⟩ 22)))))
theorem tab6LLLR_ok : every (fun p => recompute 8 5 row5 p.1 == p.2) tab6LLLR = true :=
  by decide +kernel
def tab6LLL : Tree := .fork 5898 tab6LLLL tab6LLLR
theorem tab6LLL_ok : every (fun p => recompute 8 5 row5 p.1 == p.2) tab6LLL = true :=
  by rw [tab6LLL, every, Bool.and_eq_true]; exact ⟨tab6LLLL_ok, tab6LLLR_ok⟩
def tab6LLRL : Tree := (.fork 6035 (.fork 6028 (.fork 6026 (.leaf ⟨1,3,5,2,4⟩ 22)
    (.leaf ⟨1,3,6,1,2⟩ 7))
    (.fork 6034 (.leaf ⟨1,3,6,1,4⟩ 7)
    (.leaf ⟨1,3,6,2,2⟩ 7)))
    (.fork 6411 (.fork 6036 (.leaf ⟨1,3,6,2,3⟩ 7)
    (.leaf ⟨1,3,6,2,4⟩ 7))
    (.fork 6413 (.leaf ⟨1,4,4,1,3⟩ 8)
    (.fork 6419 (.leaf ⟨1,4,4,1,5⟩ 7)
    (.leaf ⟨1,4,4,2,3⟩ 8)))))
theorem tab6LLRL_ok : every (fun p => recompute 8 5 row5 p.1 == p.2) tab6LLRL = true :=
  by decide +kernel
def tab6LLRR : Tree := (.fork 6485 (.fork 6477 (.fork 6475 (.leaf ⟨1,4,4,2,5⟩ 7)
    (.leaf ⟨1,4,5,1,3⟩ 7))
    (.fork 6483 (.leaf ⟨1,4,5,1,5⟩ 7)
    (.leaf ⟨1,4,5,2,3⟩ 7)))
    (.fork 6541 (.fork 6539 (.leaf ⟨1,4,5,2,5⟩ 7)
    (.leaf ⟨1,4,6,1,3⟩ 7))
    (.fork 6547 (.leaf ⟨1,4,6,1,5⟩ 7)
    (.fork 6549 (.leaf ⟨1,4,6,2,3⟩ 7)
    (.leaf ⟨1,4,6,2,5⟩ 7)))))
theorem tab6LLRR_ok : every (fun p => recompute 8 5 row5 p.1 == p.2) tab6LLRR = true :=
  by decide +kernel
def tab6LLR : Tree := .fork 6421 tab6LLRL tab6LLRR
theorem tab6LLR_ok : every (fun p => recompute 8 5 row5 p.1 == p.2) tab6LLR = true :=
  by rw [tab6LLR, every, Bool.and_eq_true]; exact ⟨tab6LLRL_ok, tab6LLRR_ok⟩
def tab6LL : Tree := .fork 5972 tab6LLL tab6LLR
theorem tab6LL_ok : every (fun p => recompute 8 5 row5 p.1 == p.2) tab6LL = true :=
  by rw [tab6LL, every, Bool.and_eq_true]; exact ⟨tab6LLL_ok, tab6LLR_ok⟩
def tab6LRLL : Tree := (.fork 7052 (.fork 6996 (.fork 6990 (.leaf ⟨1,5,5,1,4⟩ 1)
    (.leaf ⟨1,5,5,1,6⟩ 1))
    (.fork 6998 (.leaf ⟨1,5,5,2,4⟩ 1)
    (.leaf ⟨1,5,5,2,6⟩ 1)))
    (.fork 7565 (.fork 7060 (.leaf ⟨1,5,6,1,4⟩ 1)
    (.leaf ⟨1,5,6,2,4⟩ 1))
    (.fork 7573 (.leaf ⟨1,6,6,1,5⟩ 0)
    (.fork 9483 (.leaf ⟨1,6,6,2,5⟩ 0)
    (.leaf ⟨2,2,4,1,3⟩ 32)))))
theorem tab6LRLL_ok : every (fun p => recompute 8 5 row5 p.1 == p.2) tab6LRLL = true :=
  by decide +kernel
def tab6LRLR : Tree := (.fork 9627 (.fork 9563 (.fork 9547 (.leaf ⟨2,2,4,3,3⟩ 20)
    (.leaf ⟨2,2,5,1,3⟩ 22))
    (.fork 9611 (.leaf ⟨2,2,5,3,3⟩ 16)
    (.leaf ⟨2,2,6,1,3⟩ 7)))
    (.fork 9948 (.fork 9932 (.leaf ⟨2,2,6,3,3⟩ 7)
    (.leaf ⟨2,3,3,1,4⟩ 20))
    (.fork 9994 (.leaf ⟨2,3,3,3,4⟩ 12)
    (.fork 9995 (.leaf ⟨2,3,4,1,2⟩ 20)
    (.leaf ⟨2,3,4,1,3⟩ 20)))))
theorem tab6LRLR_ok : every (fun p => recompute 8 5 row5 p.1 == p.2) tab6LRLR = true :=
  by decide +kernel
def tab6LRL : Tree := .fork 9499 tab6LRLL tab6LRLR
theorem tab6LRL_ok : every (fun p => recompute 8 5 row5 p.1 == p.2) tab6LRL = true :=
  by rw [tab6LRL, every, Bool.and_eq_true]; exact ⟨tab6LRLL_ok, tab6LRLR_ok⟩
def tab6LRRL : Tree := (.fork 10060 (.fork 10058 (.fork 10012 (.leaf ⟨2,3,4,1,4⟩ 17)
    (.leaf ⟨2,3,4,3,4⟩ 11))
    (.fork 10059 (.leaf ⟨2,3,5,1,2⟩ 16)
    (.leaf ⟨2,3,5,1,3⟩ 16)))
    (.fork 10122 (.fork 10076 (.leaf ⟨2,3,5,1,4⟩ 16)
    (.leaf ⟨2,3,5,3,4⟩ 10))
    (.fork 10123 (.leaf ⟨2,3,6,1,2⟩ 7)
    (.fork 10124 (.leaf ⟨2,3,6,1,3⟩ 7)
    (.leaf ⟨2,3,6,1,4⟩ 7)))))
theorem tab6LRRL_ok : every (fun p => recompute 8 5 row5 p.1 == p.2) tab6LRRL = true :=
  by decide +kernel
def tab6LRRR : Tree := (.fork 10524 (.fork 10509 (.fork 10507 (.leaf ⟨2,3,6,3,4⟩ 7)
    (.leaf ⟨2,4,4,1,3⟩ 8))
    (.fork 10523 (.leaf ⟨2,4,4,1,5⟩ 7)
    (.leaf ⟨2,4,4,3,3⟩ 8)))
    (.fork 10571 (.fork 10525 (.leaf ⟨2,4,4,3,4⟩ 7)
    (.leaf ⟨2,4,4,3,5⟩ 7))
    (.fork 10573 (.leaf ⟨2,4,5,1,3⟩ 7)
    (.fork 10587 (.leaf ⟨2,4,5,1,5⟩ 7)
    (.leaf ⟨2,4,5,3,3⟩ 7)))))
theorem tab6LRRR_ok : every (fun p => recompute 8 5 row5 p.1 == p.2) tab6LRRR = true :=
  by decide +kernel
def tab6LRR : Tree := .fork 10140 tab6LRRL tab6LRRR
theorem tab6LRR_ok : every (fun p => recompute 8 5 row5 p.1 == p.2) tab6LRR = true :=
  by rw [tab6LRR, every, Bool.and_eq_true]; exact ⟨tab6LRRL_ok, tab6LRRR_ok⟩
def tab6LR : Tree := .fork 9996 tab6LRL tab6LRR
theorem tab6LR_ok : every (fun p => recompute 8 5 row5 p.1 == p.2) tab6LR = true :=
  by rw [tab6LR, every, Bool.and_eq_true]; exact ⟨tab6LRL_ok, tab6LRR_ok⟩
def tab6L : Tree := .fork 6988 tab6LL tab6LR
theorem tab6L_ok : every (fun p => recompute 8 5 row5 p.1 == p.2) tab6L = true :=
  by rw [tab6L, every, Bool.and_eq_true]; exact ⟨tab6LL_ok, tab6LR_ok⟩
def tab6RLLL : Tree := (.fork 10651 (.fork 10635 (.fork 10589 (.leaf ⟨2,4,5,3,4⟩ 7)
    (.leaf ⟨2,4,5,3,5⟩ 7))
    (.fork 10637 (.leaf ⟨2,4,6,1,3⟩ 7)
    (.leaf ⟨2,4,6,1,5⟩ 7)))
    (.fork 10653 (.fork 10652 (.leaf ⟨2,4,6,3,3⟩ 7)
    (.leaf ⟨2,4,6,3,4⟩ 7))
    (.fork 11084 (.leaf ⟨2,4,6,3,5⟩ 7)
    (.leaf ⟨2,5,5,1,4⟩ 1))))
theorem tab6RLLL_ok : every (fun p => recompute 8 5 row5 p.1 == p.2) tab6RLLL = true :=
  by decide +kernel
def tab6RLLR : Tree := (.fork 11164 (.fork 11102 (.fork 11100 (.leaf ⟨2,5,5,1,6⟩ 1)
    (.leaf ⟨2,5,5,3,4⟩ 1))
    (.fork 11148 (.leaf ⟨2,5,5,3,6⟩ 1)
    (.leaf ⟨2,5,6,1,4⟩ 1)))
    (.fork 11677 (.fork 11661 (.leaf ⟨2,5,6,3,4⟩ 1)
    (.leaf ⟨2,6,6,1,5⟩ 0))
    (.fork 14036 (.leaf ⟨2,6,6,3,5⟩ 0)
    (.fork 14052 (.leaf ⟨3,3,3,2,4⟩ 4)
    (.leaf ⟨3,3,3,4,4⟩ 1)))))
theorem tab6RLLR_ok : every (fun p => recompute 8 5 row5 p.1 == p.2) tab6RLLR = true :=
  by decide +kernel
def tab6RLL : Tree := .fork 11086 tab6RLLL tab6RLLR
theorem tab6RLL_ok : every (fun p => recompute 8 5 row5 p.1 == p.2) tab6RLL = true :=
  by rw [tab6RLL, every, Bool.and_eq_true]; exact ⟨tab6RLLL_ok, tab6RLLR_ok⟩
def tab6RLRL : Tree := (.fork 14164 (.fork 14116 (.fork 14100 (.leaf ⟨3,3,4,2,2⟩ 4)
    (.leaf ⟨3,3,4,2,4⟩ 4))
    (.fork 14162 (.leaf ⟨3,3,4,4,4⟩ 1)
    (.leaf ⟨3,3,5,2,2⟩ 4)))
    (.fork 14226 (.fork 14180 (.leaf ⟨3,3,5,2,4⟩ 4)
    (.leaf ⟨3,3,5,4,4⟩ 1))
    (.fork 14228 (.leaf ⟨3,3,6,2,2⟩ 3)
    (.fork 14244 (.leaf ⟨3,3,6,2,4⟩ 3)
    (.leaf ⟨3,3,6,4,4⟩ 1)))))
theorem tab6RLRL_ok : every (fun p => recompute 8 5 row5 p.1 == p.2) tab6RLRL = true :=
  by decide +kernel
def tab6RLRR : Tree := (.fork 14675 (.fork 14613 (.fork 14612 (.leaf ⟨3,4,4,2,3⟩ 1)
    (.leaf ⟨3,4,4,2,4⟩ 1))
    (.fork 14629 (.leaf ⟨3,4,4,2,5⟩ 1)
    (.leaf ⟨3,4,4,4,5⟩ 1)))
    (.fork 14677 (.fork 14676 (.leaf ⟨3,4,5,2,3⟩ 1)
    (.leaf ⟨3,4,5,2,4⟩ 1))
    (.fork 14693 (.leaf ⟨3,4,5,2,5⟩ 1)
    (.fork 14739 (.leaf ⟨3,4,5,4,5⟩ 1)
    (.leaf ⟨3,4,6,2,3⟩ 1)))))
theorem tab6RLRR_ok : every (fun p => recompute 8 5 row5 p.1 == p.2) tab6RLRR = true :=
  by decide +kernel
def tab6RLR : Tree := .fork 14611 tab6RLRL tab6RLRR
theorem tab6RLR_ok : every (fun p => recompute 8 5 row5 p.1 == p.2) tab6RLR = true :=
  by rw [tab6RLR, every, Bool.and_eq_true]; exact ⟨tab6RLRL_ok, tab6RLRR_ok⟩
def tab6RL : Tree := .fork 14098 tab6RLL tab6RLR
theorem tab6RL_ok : every (fun p => recompute 8 5 row5 p.1 == p.2) tab6RL = true :=
  by rw [tab6RL, every, Bool.and_eq_true]; exact ⟨tab6RLL_ok, tab6RLR_ok⟩
def tab6RRLL : Tree := (.fork 15190 (.fork 14757 (.fork 14741 (.leaf ⟨3,4,6,2,4⟩ 1)
    (.leaf ⟨3,4,6,2,5⟩ 1))
    (.fork 15188 (.leaf ⟨3,4,6,4,5⟩ 1)
    (.leaf ⟨3,5,5,2,4⟩ 1)))
    (.fork 15205 (.fork 15204 (.leaf ⟨3,5,5,2,6⟩ 1)
    (.leaf ⟨3,5,5,4,4⟩ 1))
    (.fork 15206 (.leaf ⟨3,5,5,4,5⟩ 1)
    (.fork 15252 (.leaf ⟨3,5,5,4,6⟩ 1)
    (.leaf ⟨3,5,6,2,4⟩ 1)))))
theorem tab6RRLL_ok : every (fun p => recompute 8 5 row5 p.1 == p.2) tab6RRLL = true :=
  by decide +kernel
def tab6RRLR : Tree := (.fork 18715 (.fork 15765 (.fork 15269 (.leaf ⟨3,5,6,4,4⟩ 1)
    (.leaf ⟨3,5,6,4,5⟩ 1))
    (.fork 15781 (.leaf ⟨3,6,6,2,5⟩ 0)
    (.leaf ⟨3,6,6,4,5⟩ 0)))
    (.fork 18733 (.fork 18717 (.leaf ⟨4,4,4,3,3⟩ 0)
    (.leaf ⟨4,4,4,3,5⟩ 0))
    (.fork 18779 (.leaf ⟨4,4,4,5,5⟩ 0)
    (.fork 18781 (.leaf ⟨4,4,5,3,3⟩ 0)
    (.leaf ⟨4,4,5,3,5⟩ 0)))))
theorem tab6RRLR_ok : every (fun p => recompute 8 5 row5 p.1 == p.2) tab6RRLR = true :=
  by decide +kernel
def tab6RRL : Tree := .fork 15268 tab6RRLL tab6RRLR
theorem tab6RRL_ok : every (fun p => recompute 8 5 row5 p.1 == p.2) tab6RRL = true :=
  by rw [tab6RRL, every, Bool.and_eq_true]; exact ⟨tab6RRLL_ok, tab6RRLR_ok⟩
def tab6RRRL : Tree := (.fork 19292 (.fork 18845 (.fork 18843 (.leaf ⟨4,4,5,5,5⟩ 0)
    (.leaf ⟨4,4,6,3,3⟩ 0))
    (.fork 18861 (.leaf ⟨4,4,6,3,5⟩ 0)
    (.leaf ⟨4,4,6,5,5⟩ 0)))
    (.fork 19294 (.fork 19293 (.leaf ⟨4,5,5,3,4⟩ 0)
    (.leaf ⟨4,5,5,3,5⟩ 0))
    (.fork 19310 (.leaf ⟨4,5,5,3,6⟩ 0)
    (.fork 19356 (.leaf ⟨4,5,5,5,6⟩ 0)
    (.leaf ⟨4,5,6,3,4⟩ 0)))))
theorem tab6RRRL_ok : every (fun p => recompute 8 5 row5 p.1 == p.2) tab6RRRL = true :=
  by decide +kernel
def tab6RRRR : Tree := (.fork 23398 (.fork 19885 (.fork 19869 (.leaf ⟨4,5,6,3,5⟩ 0)
    (.leaf ⟨4,6,6,3,5⟩ 0))
    (.fork 23396 (.leaf ⟨4,6,6,5,5⟩ 0)
    (.leaf ⟨5,5,5,4,4⟩ 0)))
    (.fork 23460 (.fork 23414 (.leaf ⟨5,5,5,4,6⟩ 0)
    (.leaf ⟨5,5,5,6,6⟩ 0))
    (.fork 23973 (.leaf ⟨5,5,6,4,4⟩ 0)
    (.fork 28077 (.leaf ⟨5,6,6,4,5⟩ 0)
    (.leaf ⟨6,6,6,5,5⟩ 0)))))
theorem tab6RRRR_ok : every (fun p => recompute 8 5 row5 p.1 == p.2) tab6RRRR = true :=
  by decide +kernel
def tab6RRR : Tree := .fork 19357 tab6RRRL tab6RRRR
theorem tab6RRR_ok : every (fun p => recompute 8 5 row5 p.1 == p.2) tab6RRR = true :=
  by rw [tab6RRR, every, Bool.and_eq_true]; exact ⟨tab6RRRL_ok, tab6RRRR_ok⟩
def tab6RR : Tree := .fork 18797 tab6RRL tab6RRR
theorem tab6RR_ok : every (fun p => recompute 8 5 row5 p.1 == p.2) tab6RR = true :=
  by rw [tab6RR, every, Bool.and_eq_true]; exact ⟨tab6RRL_ok, tab6RRR_ok⟩
def tab6R : Tree := .fork 14740 tab6RL tab6RR
theorem tab6R_ok : every (fun p => recompute 8 5 row5 p.1 == p.2) tab6R = true :=
  by rw [tab6R, every, Bool.and_eq_true]; exact ⟨tab6RL_ok, tab6RR_ok⟩
def tab6 : Tree := .fork 10588 tab6L tab6R
theorem tab6_ok : every (fun p => recompute 8 5 row5 p.1 == p.2) tab6 = true :=
  by rw [tab6, every, Bool.and_eq_true]; exact ⟨tab6L_ok, tab6R_ok⟩
def row6 := readRow 8 6 tab6
theorem row6_ok : row6 = cap 8 6 :=
  check_row 8 5 row5 row5_ok tab6 tab6_ok
def tab7LLLL : Tree := (.fork 1355 (.fork 1291 (.leaf ⟨0,2,3,1,3⟩ 68)
    (.leaf ⟨0,2,4,1,3⟩ 64))
    (.fork 1738 (.leaf ⟨0,2,5,1,3⟩ 29)
    (.fork 1740 (.leaf ⟨0,3,3,1,2⟩ 34)
    (.leaf ⟨0,3,3,1,4⟩ 30))))
theorem tab7LLLL_ok : every (fun p => recompute 8 6 row6 p.1 == p.2) tab7LLLL = true :=
  by decide +kernel
def tab7LLLR : Tree := (.fork 1868 (.fork 1804 (.leaf ⟨0,3,4,1,2⟩ 30)
    (.fork 1866 (.leaf ⟨0,3,4,1,4⟩ 29)
    (.leaf ⟨0,3,5,1,2⟩ 29)))
    (.fork 2315 (.leaf ⟨0,3,5,1,4⟩ 29)
    (.fork 2317 (.leaf ⟨0,4,4,1,3⟩ 8)
    (.leaf ⟨0,4,4,1,5⟩ 8))))
theorem tab7LLLR_ok : every (fun p => recompute 8 6 row6 p.1 == p.2) tab7LLLR = true :=
  by decide +kernel
def tab7LLL : Tree := .fork 1802 tab7LLLL tab7LLLR
theorem tab7LLL_ok : every (fun p => recompute 8 6 row6 p.1 == p.2) tab7LLL = true :=
  by rw [tab7LLL, every, Bool.and_eq_true]; exact ⟨tab7LLLL_ok, tab7LLLR_ok⟩
def tab7LLRL : Tree := (.fork 5315 (.fork 2892 (.leaf ⟨0,4,5,1,3⟩ 8)
    (.leaf ⟨0,5,5,1,4⟩ 1))
    (.fork 5331 (.leaf ⟨1,2,3,0,3⟩ 58)
    (.fork 5379 (.leaf ⟨1,2,3,2,3⟩ 46)
    (.leaf ⟨1,2,4,0,3⟩ 54))))
theorem tab7LLRL_ok : every (fun p => recompute 8 6 row6 p.1 == p.2) tab7LLRL = true :=
  by decide +kernel
def tab7LLRR : Tree := (.fork 5826 (.fork 5443 (.leaf ⟨1,2,4,2,3⟩ 42)
    (.fork 5459 (.leaf ⟨1,2,5,0,3⟩ 29)
    (.leaf ⟨1,2,5,2,3⟩ 29)))
    (.fork 5828 (.leaf ⟨1,3,3,0,2⟩ 34)
    (.fork 5842 (.leaf ⟨1,3,3,0,4⟩ 30)
    (.leaf ⟨1,3,3,2,2⟩ 34))))
theorem tab7LLRR_ok : every (fun p => recompute 8 6 row6 p.1 == p.2) tab7LLRR = true :=
  by decide +kernel
def tab7LLR : Tree := .fork 5395 tab7LLRL tab7LLRR
theorem tab7LLR_ok : every (fun p => recompute 8 6 row6 p.1 == p.2) tab7LLR = true :=
  by rw [tab7LLR, every, Bool.and_eq_true]; exact ⟨tab7LLRL_ok, tab7LLRR_ok⟩
def tab7LL : Tree := .fork 2379 tab7LLL tab7LLR
theorem tab7LL_ok : every (fun p => recompute 8 6 row6 p.1 == p.2) tab7LL = true :=
  by rw [tab7LL, every, Bool.and_eq_true]; exact ⟨tab7LLL_ok, tab7LLR_ok⟩
def tab7LRLL : Tree := (.fork 5892 (.fork 5890 (.leaf ⟨1,3,3,2,4⟩ 30)
    (.leaf ⟨1,3,4,0,2⟩ 30))
    (.fork 5906 (.leaf ⟨1,3,4,0,4⟩ 29)
    (.fork 5907 (.leaf ⟨1,3,4,2,2⟩ 30)
    (.leaf ⟨1,3,4,2,3⟩ 30))))
theorem tab7LRLL_ok : every (fun p => recompute 8 6 row6 p.1 == p.2) tab7LRLL = true :=
  by decide +kernel
def tab7LRLR : Tree := (.fork 5970 (.fork 5954 (.leaf ⟨1,3,4,2,4⟩ 29)
    (.fork 5956 (.leaf ⟨1,3,5,0,2⟩ 29)
    (.leaf ⟨1,3,5,0,4⟩ 29)))
    (.fork 5971 (.leaf ⟨1,3,5,2,2⟩ 29)
    (.fork 5972 (.leaf ⟨1,3,5,2,3⟩ 29)
    (.leaf ⟨1,3,5,2,4⟩ 29))))
theorem tab7LRLR_ok : every (fun p => recompute 8 6 row6 p.1 == p.2) tab7LRLR = true :=
  by decide +kernel
def tab7LRL : Tree := .fork 5908 tab7LRLL tab7LRLR
theorem tab7LRL_ok : every (fun p => recompute 8 6 row6 p.1 == p.2) tab7LRL = true :=
  by rw [tab7LRL, every, Bool.and_eq_true]; exact ⟨tab7LRLL_ok, tab7LRLR_ok⟩
def tab7LRRL : Tree := (.fork 6421 (.fork 6405 (.leaf ⟨1,4,4,0,3⟩ 8)
    (.fork 6419 (.leaf ⟨1,4,4,0,5⟩ 8)
    (.leaf ⟨1,4,4,2,3⟩ 8)))
    (.fork 6467 (.leaf ⟨1,4,4,2,5⟩ 8)
    (.fork 6483 (.leaf ⟨1,4,5,0,3⟩ 8)
    (.leaf ⟨1,4,5,2,3⟩ 8))))
theorem tab7LRRL_ok : every (fun p => recompute 8 6 row6 p.1 == p.2) tab7LRRL = true :=
  by decide +kernel
def tab7LRRR : Tree := (.fork 9419 (.fork 6996 (.leaf ⟨1,5,5,0,4⟩ 1)
    (.fork 9371 (.leaf ⟨1,5,5,2,4⟩ 1)
    (.leaf ⟨2,2,2,3,3⟩ 13)))
    (.fork 9483 (.leaf ⟨2,2,3,1,3⟩ 24)
    (.fork 9499 (.leaf ⟨2,2,4,1,3⟩ 24)
    (.leaf ⟨2,2,4,3,3⟩ 12))))
theorem tab7LRRR_ok : every (fun p => recompute 8 6 row6 p.1 == p.2) tab7LRRR = true :=
  by decide +kernel
def tab7LRR : Tree := .fork 6980 tab7LRRL tab7LRRR
theorem tab7LRR_ok : every (fun p => recompute 8 6 row6 p.1 == p.2) tab7LRR = true :=
  by rw [tab7LRR, every, Bool.and_eq_true]; exact ⟨tab7LRRL_ok, tab7LRRR_ok⟩
def tab7LR : Tree := .fork 6403 tab7LRL tab7LRR
theorem tab7LR_ok : every (fun p => recompute 8 6 row6 p.1 == p.2) tab7LR = true :=
  by rw [tab7LR, every, Bool.and_eq_true]; exact ⟨tab7LRL_ok, tab7LRR_ok⟩
def tab7L : Tree := .fork 5844 tab7LL tab7LR
theorem tab7L_ok : every (fun p => recompute 8 6 row6 p.1 == p.2) tab7L = true :=
  by rw [tab7L, every, Bool.and_eq_true]; exact ⟨tab7LL_ok, tab7LR_ok⟩
def tab7RLLL : Tree := (.fork 9930 (.fork 9563 (.leaf ⟨2,2,5,1,3⟩ 19)
    (.leaf ⟨2,2,5,3,3⟩ 11))
    (.fork 9932 (.leaf ⟨2,3,3,1,2⟩ 13)
    (.fork 9948 (.leaf ⟨2,3,3,1,4⟩ 12)
    (.leaf ⟨2,3,3,3,4⟩ 8))))
theorem tab7RLLL_ok : every (fun p => recompute 8 6 row6 p.1 == p.2) tab7RLLL = true :=
  by decide +kernel
def tab7RLLR : Tree := (.fork 10012 (.fork 9995 (.leaf ⟨2,3,4,1,2⟩ 12)
    (.fork 9996 (.leaf ⟨2,3,4,1,3⟩ 12)
    (.leaf ⟨2,3,4,1,4⟩ 11)))
    (.fork 10058 (.leaf ⟨2,3,4,3,4⟩ 8)
    (.fork 10059 (.leaf ⟨2,3,5,1,2⟩ 11)
    (.leaf ⟨2,3,5,1,3⟩ 11))))
theorem tab7RLLR_ok : every (fun p => recompute 8 6 row6 p.1 == p.2) tab7RLLR = true :=
  by decide +kernel
def tab7RLL : Tree := .fork 9994 tab7RLLL tab7RLLR
theorem tab7RLL_ok : every (fun p => recompute 8 6 row6 p.1 == p.2) tab7RLL = true :=
  by rw [tab7RLL, every, Bool.and_eq_true]; exact ⟨tab7RLLL_ok, tab7RLLR_ok⟩
def tab7RLRL : Tree := (.fork 10509 (.fork 10076 (.leaf ⟨2,3,5,1,4⟩ 11)
    (.fork 10507 (.leaf ⟨2,3,5,3,4⟩ 8)
    (.leaf ⟨2,4,4,1,3⟩ 8)))
    (.fork 10523 (.leaf ⟨2,4,4,1,5⟩ 8)
    (.fork 10524 (.leaf ⟨2,4,4,3,3⟩ 8)
    (.leaf ⟨2,4,4,3,4⟩ 8))))
theorem tab7RLRL_ok : every (fun p => recompute 8 6 row6 p.1 == p.2) tab7RLRL = true :=
  by decide +kernel
def tab7RLRR : Tree := (.fork 10588 (.fork 10571 (.leaf ⟨2,4,4,3,5⟩ 8)
    (.fork 10587 (.leaf ⟨2,4,5,1,3⟩ 8)
    (.leaf ⟨2,4,5,3,3⟩ 8)))
    (.fork 11084 (.leaf ⟨2,4,5,3,4⟩ 8)
    (.fork 11100 (.leaf ⟨2,5,5,1,4⟩ 1)
    (.leaf ⟨2,5,5,3,4⟩ 1))))
theorem tab7RLRR_ok : every (fun p => recompute 8 6 row6 p.1 == p.2) tab7RLRR = true :=
  by decide +kernel
def tab7RLR : Tree := .fork 10525 tab7RLRL tab7RLRR
theorem tab7RLR_ok : every (fun p => recompute 8 6 row6 p.1 == p.2) tab7RLR = true :=
  by rw [tab7RLR, every, Bool.and_eq_true]; exact ⟨tab7RLRL_ok, tab7RLRR_ok⟩
def tab7RL : Tree := .fork 10060 tab7RLL tab7RLR
theorem tab7RL_ok : every (fun p => recompute 8 6 row6 p.1 == p.2) tab7RL = true :=
  by rw [tab7RL, every, Bool.and_eq_true]; exact ⟨tab7RLL_ok, tab7RLR_ok⟩
def tab7RRLL : Tree := (.fork 14052 (.fork 14036 (.leaf ⟨3,3,3,2,2⟩ 1)
    (.leaf ⟨3,3,3,2,4⟩ 1))
    (.fork 14098 (.leaf ⟨3,3,3,4,4⟩ 1)
    (.fork 14100 (.leaf ⟨3,3,4,2,2⟩ 1)
    (.leaf ⟨3,3,4,2,4⟩ 1))))
theorem tab7RRLL_ok : every (fun p => recompute 8 6 row6 p.1 == p.2) tab7RRLL = true :=
  by decide +kernel
def tab7RRLR : Tree := (.fork 14180 (.fork 14162 (.leaf ⟨3,3,4,4,4⟩ 1)
    (.fork 14164 (.leaf ⟨3,3,5,2,2⟩ 1)
    (.leaf ⟨3,3,5,2,4⟩ 1)))
    (.fork 14611 (.leaf ⟨3,3,5,4,4⟩ 1)
    (.fork 14612 (.leaf ⟨3,4,4,2,3⟩ 1)
    (.leaf ⟨3,4,4,2,4⟩ 1))))
theorem tab7RRLR_ok : every (fun p => recompute 8 6 row6 p.1 == p.2) tab7RRLR = true :=
  by decide +kernel
def tab7RRL : Tree := .fork 14116 tab7RRLL tab7RRLR
theorem tab7RRL_ok : every (fun p => recompute 8 6 row6 p.1 == p.2) tab7RRL = true :=
  by rw [tab7RRL, every, Bool.and_eq_true]; exact ⟨tab7RRLL_ok, tab7RRLR_ok⟩
def tab7RRRL : Tree := (.fork 14676 (.fork 14629 (.leaf ⟨3,4,4,2,5⟩ 1)
    (.fork 14675 (.leaf ⟨3,4,4,4,5⟩ 1)
    (.leaf ⟨3,4,5,2,3⟩ 1)))
    (.fork 15188 (.leaf ⟨3,4,5,2,4⟩ 1)
    (.fork 15204 (.leaf ⟨3,5,5,2,4⟩ 1)
    (.leaf ⟨3,5,5,4,4⟩ 1))))
theorem tab7RRRL_ok : every (fun p => recompute 8 6 row6 p.1 == p.2) tab7RRRL = true :=
  by decide +kernel
def tab7RRRR : Tree := (.fork 18779 (.fork 18717 (.leaf ⟨4,4,4,3,3⟩ 0)
    (.fork 18733 (.leaf ⟨4,4,4,3,5⟩ 0)
    (.leaf ⟨4,4,4,5,5⟩ 0)))
    (.fork 19292 (.leaf ⟨4,4,5,3,3⟩ 0)
    (.fork 23396 (.leaf ⟨4,5,5,3,4⟩ 0)
    (.leaf ⟨5,5,5,4,4⟩ 0))))
theorem tab7RRRR_ok : every (fun p => recompute 8 6 row6 p.1 == p.2) tab7RRRR = true :=
  by decide +kernel
def tab7RRR : Tree := .fork 18715 tab7RRRL tab7RRRR
theorem tab7RRR_ok : every (fun p => recompute 8 6 row6 p.1 == p.2) tab7RRR = true :=
  by rw [tab7RRR, every, Bool.and_eq_true]; exact ⟨tab7RRRL_ok, tab7RRRR_ok⟩
def tab7RR : Tree := .fork 14613 tab7RRL tab7RRR
theorem tab7RR_ok : every (fun p => recompute 8 6 row6 p.1 == p.2) tab7RR = true :=
  by rw [tab7RR, every, Bool.and_eq_true]; exact ⟨tab7RRL_ok, tab7RRR_ok⟩
def tab7R : Tree := .fork 14034 tab7RL tab7RR
theorem tab7R_ok : every (fun p => recompute 8 6 row6 p.1 == p.2) tab7R = true :=
  by rw [tab7R, every, Bool.and_eq_true]; exact ⟨tab7RL_ok, tab7RR_ok⟩
def tab7 : Tree := .fork 9547 tab7L tab7R
theorem tab7_ok : every (fun p => recompute 8 6 row6 p.1 == p.2) tab7 = true :=
  by rw [tab7, every, Bool.and_eq_true]; exact ⟨tab7L_ok, tab7R_ok⟩
def row7 := readRow 8 7 tab7
theorem row7_ok : row7 = cap 8 7 :=
  check_row 8 6 row6 row6_ok tab7 tab7_ok
def tab8LLL : Tree := (.fork 1291 (.fork 1227 (.leaf ⟨0,2,2,1,2⟩ 102)
    (.leaf ⟨0,2,3,1,3⟩ 94))
    (.fork 1738 (.leaf ⟨0,2,4,1,3⟩ 93)
    (.fork 1740 (.leaf ⟨0,3,3,1,2⟩ 38)
    (.leaf ⟨0,3,3,1,4⟩ 37))))
theorem tab8LLL_ok : every (fun p => recompute 8 7 row7 p.1 == p.2) tab8LLL = true :=
  by decide +kernel
def tab8LLR : Tree := (.fork 4754 (.fork 2315 (.leaf ⟨0,3,4,1,2⟩ 37)
    (.leaf ⟨0,4,4,1,3⟩ 9))
    (.fork 5250 (.leaf ⟨1,1,2,2,2⟩ 59)
    (.fork 5315 (.leaf ⟨1,2,2,0,2⟩ 59)
    (.leaf ⟨1,2,3,0,3⟩ 54))))
theorem tab8LLR_ok : every (fun p => recompute 8 7 row7 p.1 == p.2) tab8LLR = true :=
  by decide +kernel
def tab8LL : Tree := .fork 1802 tab8LLL tab8LLR
theorem tab8LL_ok : every (fun p => recompute 8 7 row7 p.1 == p.2) tab8LL = true :=
  by rw [tab8LL, every, Bool.and_eq_true]; exact ⟨tab8LLL_ok, tab8LLR_ok⟩
def tab8LRL : Tree := (.fork 5395 (.fork 5379 (.leaf ⟨1,2,3,2,3⟩ 42)
    (.leaf ⟨1,2,4,0,3⟩ 53))
    (.fork 5826 (.leaf ⟨1,2,4,2,3⟩ 41)
    (.fork 5828 (.leaf ⟨1,3,3,0,2⟩ 38)
    (.leaf ⟨1,3,3,0,4⟩ 37))))
theorem tab8LRL_ok : every (fun p => recompute 8 7 row7 p.1 == p.2) tab8LRL = true :=
  by decide +kernel
def tab8LRR : Tree := (.fork 5890 (.fork 5844 (.leaf ⟨1,3,3,2,2⟩ 38)
    (.leaf ⟨1,3,3,2,4⟩ 37))
    (.fork 5906 (.leaf ⟨1,3,4,0,2⟩ 37)
    (.fork 5907 (.leaf ⟨1,3,4,2,2⟩ 37)
    (.leaf ⟨1,3,4,2,3⟩ 37))))
theorem tab8LRR_ok : every (fun p => recompute 8 7 row7 p.1 == p.2) tab8LRR = true :=
  by decide +kernel
def tab8LR : Tree := .fork 5842 tab8LRL tab8LRR
theorem tab8LR_ok : every (fun p => recompute 8 7 row7 p.1 == p.2) tab8LR = true :=
  by rw [tab8LR, every, Bool.and_eq_true]; exact ⟨tab8LRL_ok, tab8LRR_ok⟩
def tab8L : Tree := .fork 5331 tab8LL tab8LR
theorem tab8L_ok : every (fun p => recompute 8 7 row7 p.1 == p.2) tab8L = true :=
  by rw [tab8L, every, Bool.and_eq_true]; exact ⟨tab8LL_ok, tab8LR_ok⟩
def tab8RLL : Tree := (.fork 9353 (.fork 6419 (.leaf ⟨1,4,4,0,3⟩ 9)
    (.leaf ⟨1,4,4,2,3⟩ 9))
    (.fork 9371 (.leaf ⟨2,2,2,1,1⟩ 14)
    (.fork 9419 (.leaf ⟨2,2,2,3,3⟩ 9)
    (.leaf ⟨2,2,3,1,3⟩ 13))))
theorem tab8RLL_ok : every (fun p => recompute 8 7 row7 p.1 == p.2) tab8RLL = true :=
  by decide +kernel
def tab8RLR : Tree := (.fork 9930 (.fork 9499 (.leaf ⟨2,2,4,1,3⟩ 13)
    (.leaf ⟨2,2,4,3,3⟩ 9))
    (.fork 9932 (.leaf ⟨2,3,3,1,2⟩ 9)
    (.fork 9948 (.leaf ⟨2,3,3,1,4⟩ 9)
    (.leaf ⟨2,3,3,3,4⟩ 9))))
theorem tab8RLR_ok : every (fun p => recompute 8 7 row7 p.1 == p.2) tab8RLR = true :=
  by decide +kernel
def tab8RL : Tree := .fork 9483 tab8RLL tab8RLR
theorem tab8RL_ok : every (fun p => recompute 8 7 row7 p.1 == p.2) tab8RL = true :=
  by rw [tab8RL, every, Bool.and_eq_true]; exact ⟨tab8RLL_ok, tab8RLR_ok⟩
def tab8RRL : Tree := (.fork 10507 (.fork 9995 (.leaf ⟨2,3,4,1,2⟩ 9)
    (.leaf ⟨2,3,4,1,3⟩ 9))
    (.fork 10523 (.leaf ⟨2,4,4,1,3⟩ 9)
    (.fork 14034 (.leaf ⟨2,4,4,3,3⟩ 9)
    (.leaf ⟨3,3,3,2,2⟩ 1))))
theorem tab8RRL_ok : every (fun p => recompute 8 7 row7 p.1 == p.2) tab8RRL = true :=
  by decide +kernel
def tab8RRR : Tree := (.fork 14098 (.fork 14052 (.leaf ⟨3,3,3,2,4⟩ 1)
    (.leaf ⟨3,3,3,4,4⟩ 1))
    (.fork 14611 (.leaf ⟨3,3,4,2,2⟩ 1)
    (.fork 18715 (.leaf ⟨3,4,4,2,3⟩ 1)
    (.leaf ⟨4,4,4,3,3⟩ 0))))
theorem tab8RRR_ok : every (fun p => recompute 8 7 row7 p.1 == p.2) tab8RRR = true :=
  by decide +kernel
def tab8RR : Tree := .fork 14036 tab8RRL tab8RRR
theorem tab8RR_ok : every (fun p => recompute 8 7 row7 p.1 == p.2) tab8RR = true :=
  by rw [tab8RR, every, Bool.and_eq_true]; exact ⟨tab8RRL_ok, tab8RRR_ok⟩
def tab8R : Tree := .fork 9994 tab8RL tab8RR
theorem tab8R_ok : every (fun p => recompute 8 7 row7 p.1 == p.2) tab8R = true :=
  by rw [tab8R, every, Bool.and_eq_true]; exact ⟨tab8RL_ok, tab8RR_ok⟩
def tab8 : Tree := .fork 6403 tab8L tab8R
theorem tab8_ok : every (fun p => recompute 8 7 row7 p.1 == p.2) tab8 = true :=
  by rw [tab8, every, Bool.and_eq_true]; exact ⟨tab8L_ok, tab8R_ok⟩
def row8 := readRow 8 8 tab8
theorem row8_ok : row8 = cap 8 8 :=
  check_row 8 7 row7 row7_ok tab8 tab8_ok
def tab9L : Tree := (.fork 4673 (.fork 1227 (.fork 1162 (.leaf ⟨0,1,1,1,1⟩ 161)
    (.leaf ⟨0,2,2,1,2⟩ 132))
    (.fork 1738 (.leaf ⟨0,2,3,1,3⟩ 130)
    (.leaf ⟨0,3,3,1,2⟩ 46)))
    (.fork 5250 (.fork 4754 (.leaf ⟨1,1,1,0,1⟩ 73)
    (.leaf ⟨1,1,2,2,2⟩ 51))
    (.fork 5315 (.leaf ⟨1,2,2,0,2⟩ 51)
    (.leaf ⟨1,2,3,0,3⟩ 50))))
theorem tab9L_ok : every (fun p => recompute 8 8 row8 p.1 == p.2) tab9L = true :=
  by decide +kernel
def tab9R : Tree := (.fork 9371 (.fork 5842 (.fork 5826 (.leaf ⟨1,2,3,2,3⟩ 46)
    (.leaf ⟨1,3,3,0,2⟩ 46))
    (.fork 9353 (.leaf ⟨1,3,3,2,2⟩ 46)
    (.leaf ⟨2,2,2,1,1⟩ 10)))
    (.fork 9930 (.fork 9419 (.leaf ⟨2,2,2,3,3⟩ 10)
    (.leaf ⟨2,2,3,1,3⟩ 10))
    (.fork 14034 (.leaf ⟨2,3,3,1,2⟩ 10)
    (.leaf ⟨3,3,3,2,2⟩ 1))))
theorem tab9R_ok : every (fun p => recompute 8 8 row8 p.1 == p.2) tab9R = true :=
  by decide +kernel
def tab9 : Tree := .fork 5331 tab9L tab9R
theorem tab9_ok : every (fun p => recompute 8 8 row8 p.1 == p.2) tab9 = true :=
  by rw [tab9, every, Bool.and_eq_true]; exact ⟨tab9L_ok, tab9R_ok⟩
def row9 := readRow 8 9 tab9
theorem row9_ok : row9 = cap 8 9 :=
  check_row 8 8 row8 row8_ok tab9 tab9_ok
def tab10 : Tree := (.fork 4673 (.fork 585 (.leaf ⟨0,0,0,0,0⟩ 234)
    (.fork 1162 (.leaf ⟨0,1,1,1,1⟩ 183)
    (.leaf ⟨0,2,2,1,2⟩ 176)))
    (.fork 5250 (.fork 4754 (.leaf ⟨1,1,1,0,1⟩ 61)
    (.leaf ⟨1,1,2,2,2⟩ 56))
    (.fork 9353 (.leaf ⟨1,2,2,0,2⟩ 56)
    (.leaf ⟨2,2,2,1,1⟩ 11))))
theorem tab10_ok : every (fun p => recompute 8 9 row9 p.1 == p.2) tab10 = true :=
  by decide +kernel
def row10 := readRow 8 10 tab10
theorem row10_ok : row10 = cap 8 10 :=
  check_row 8 9 row9 row9_ok tab10 tab10_ok
def tab11 : Tree := (.fork 585 (.leaf ⟨0,0,0,0,0⟩ 244)
    (.fork 4673 (.leaf ⟨0,1,1,1,1⟩ 232)
    (.leaf ⟨1,1,1,0,1⟩ 67)))
theorem tab11_ok : every (fun p => recompute 8 10 row10 p.1 == p.2) tab11 = true :=
  by decide +kernel
def row11 := readRow 8 11 tab11
theorem row11_ok : row11 = cap 8 11 :=
  check_row 8 10 row10 row10_ok tab11 tab11_ok
def tab12 : Tree := (.leaf ⟨0,0,0,0,0⟩ 299)
theorem tab12_ok : every (fun p => recompute 8 11 row11 p.1 == p.2) tab12 = true :=
  by decide +kernel
def row12 := readRow 8 12 tab12
theorem row12_ok : row12 = cap 8 12 :=
  check_row 8 11 row11 row11_ok tab12 tab12_ok
def bounds : Nat → Fn
  | 0 => row0
  | 1 => row1
  | 2 => row2
  | 3 => row3
  | 4 => row4
  | 5 => row5
  | 6 => row6
  | 7 => row7
  | 8 => row8
  | 9 => row9
  | 10 => row10
  | 11 => row11
  | 12 => row12
  | u => cap 8 u
theorem exact_bounds (u : Nat) : bounds u = cap 8 u := by
  match u with
  | 0 => exact row0_ok
  | 1 => exact row1_ok
  | 2 => exact row2_ok
  | 3 => exact row3_ok
  | 4 => exact row4_ok
  | 5 => exact row5_ok
  | 6 => exact row6_ok
  | 7 => exact row7_ok
  | 8 => exact row8_ok
  | 9 => exact row9_ok
  | 10 => exact row10_ok
  | 11 => exact row11_ok
  | 12 => exact row12_ok
  | _+13 => rfl
#print axioms exact_bounds
end SAIL.Lawrence.Finite.Kernel.R8
