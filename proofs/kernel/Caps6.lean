import Fast
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32000
namespace SAIL.Lawrence.Finite.Kernel.R6
def row0 : Fn := fun z => fiveFlag z 6
theorem row0_ok : row0 = cap 6 0 := by funext z; rfl
def tab1 : Tree := (.fork 18789 (.fork 18733 (.fork 18725 (.leaf ⟨4,4,4,4,4⟩ 2)
    (.leaf ⟨4,4,4,4,5⟩ 1))
    (.fork 18788 (.leaf ⟨4,4,4,5,5⟩ 0)
    (.leaf ⟨4,4,5,4,4⟩ 1)))
    (.fork 19300 (.fork 18797 (.leaf ⟨4,4,5,4,5⟩ 0)
    (.leaf ⟨4,4,5,5,5⟩ 0))
    (.fork 19301 (.leaf ⟨4,5,5,4,4⟩ 0)
    (.fork 23396 (.leaf ⟨4,5,5,4,5⟩ 0)
    (.leaf ⟨5,5,5,4,4⟩ 0)))))
theorem tab1_ok : every (fun p => recompute 6 0 row0 p.1 == p.2) tab1 = true :=
  by decide +kernel
def row1 := readRow 6 1 tab1
theorem row1_ok : row1 = cap 6 1 :=
  check_row 6 0 row0 row0_ok tab1 tab1_ok
def tab2LL : Tree := (.fork 14171 (.fork 14108 (.leaf ⟨3,3,4,3,3⟩ 3)
    (.fork 14116 (.leaf ⟨3,3,4,3,4⟩ 2)
    (.leaf ⟨3,3,4,4,4⟩ 0)))
    (.fork 14172 (.leaf ⟨3,3,5,3,3⟩ 1)
    (.fork 14180 (.leaf ⟨3,3,5,3,4⟩ 1)
    (.leaf ⟨3,3,5,4,4⟩ 0))))
theorem tab2LL_ok : every (fun p => recompute 6 1 row1 p.1 == p.2) tab2LL = true :=
  by decide +kernel
def tab2LR : Tree := (.fork 14683 (.fork 14621 (.leaf ⟨3,4,4,3,3⟩ 1)
    (.fork 14629 (.leaf ⟨3,4,4,3,5⟩ 0)
    (.leaf ⟨3,4,4,4,5⟩ 0)))
    (.fork 14684 (.leaf ⟨3,4,5,3,3⟩ 0)
    (.fork 14685 (.leaf ⟨3,4,5,3,4⟩ 0)
    (.leaf ⟨3,4,5,3,5⟩ 0))))
theorem tab2LR_ok : every (fun p => recompute 6 1 row1 p.1 == p.2) tab2LR = true :=
  by decide +kernel
def tab2L : Tree := .fork 14619 tab2LL tab2LR
theorem tab2L_ok : every (fun p => recompute 6 1 row1 p.1 == p.2) tab2L = true :=
  by rw [tab2L, every, Bool.and_eq_true]; exact ⟨tab2LL_ok, tab2LR_ok⟩
def tab2RL : Tree := (.fork 15205 (.fork 15196 (.leaf ⟨3,4,5,4,5⟩ 0)
    (.fork 15204 (.leaf ⟨3,5,5,3,4⟩ 0)
    (.leaf ⟨3,5,5,4,4⟩ 0)))
    (.fork 18715 (.leaf ⟨3,5,5,4,5⟩ 0)
    (.fork 18717 (.leaf ⟨4,4,4,3,3⟩ 0)
    (.leaf ⟨4,4,4,3,5⟩ 0))))
theorem tab2RL_ok : every (fun p => recompute 6 1 row1 p.1 == p.2) tab2RL = true :=
  by decide +kernel
def tab2RR : Tree := (.fork 18797 (.fork 18779 (.leaf ⟨4,4,4,5,5⟩ 0)
    (.fork 18781 (.leaf ⟨4,4,5,3,3⟩ 0)
    (.leaf ⟨4,4,5,3,5⟩ 0)))
    (.fork 19293 (.fork 19292 (.leaf ⟨4,4,5,5,5⟩ 0)
    (.leaf ⟨4,5,5,3,4⟩ 0))
    (.fork 23396 (.leaf ⟨4,5,5,3,5⟩ 0)
    (.leaf ⟨5,5,5,4,4⟩ 0))))
theorem tab2RR_ok : every (fun p => recompute 6 1 row1 p.1 == p.2) tab2RR = true :=
  by decide +kernel
def tab2R : Tree := .fork 18733 tab2RL tab2RR
theorem tab2R_ok : every (fun p => recompute 6 1 row1 p.1 == p.2) tab2R = true :=
  by rw [tab2R, every, Bool.and_eq_true]; exact ⟨tab2RL_ok, tab2RR_ok⟩
def tab2 : Tree := .fork 14693 tab2L tab2R
theorem tab2_ok : every (fun p => recompute 6 1 row1 p.1 == p.2) tab2 = true :=
  by rw [tab2, every, Bool.and_eq_true]; exact ⟨tab2L_ok, tab2R_ok⟩
def row2 := readRow 6 2 tab2
theorem row2_ok : row2 = cap 6 2 :=
  check_row 6 1 row1 row1_ok tab2 tab2_ok
def tab3LLL : Tree := (.fork 9563 (.fork 9499 (.leaf ⟨2,2,4,2,3⟩ 4)
    (.fork 9555 (.leaf ⟨2,2,4,3,3⟩ 2)
    (.leaf ⟨2,2,5,2,3⟩ 1)))
    (.fork 10002 (.leaf ⟨2,2,5,3,3⟩ 1)
    (.fork 10003 (.leaf ⟨2,3,4,2,2⟩ 2)
    (.leaf ⟨2,3,4,2,3⟩ 2))))
theorem tab3LLL_ok : every (fun p => recompute 6 2 row2 p.1 == p.2) tab3LLL = true :=
  by decide +kernel
def tab3LLR : Tree := (.fork 10067 (.fork 10012 (.leaf ⟨2,3,4,2,4⟩ 1)
    (.fork 10066 (.leaf ⟨2,3,4,3,4⟩ 0)
    (.leaf ⟨2,3,5,2,2⟩ 1)))
    (.fork 10068 (.leaf ⟨2,3,5,2,3⟩ 1)
    (.fork 10076 (.leaf ⟨2,3,5,2,4⟩ 1)
    (.leaf ⟨2,3,5,3,4⟩ 0))))
theorem tab3LLR_ok : every (fun p => recompute 6 2 row2 p.1 == p.2) tab3LLR = true :=
  by decide +kernel
def tab3LL : Tree := .fork 10004 tab3LLL tab3LLR
theorem tab3LL_ok : every (fun p => recompute 6 2 row2 p.1 == p.2) tab3LL = true :=
  by rw [tab3LL, every, Bool.and_eq_true]; exact ⟨tab3LLL_ok, tab3LLR_ok⟩
def tab3LRL : Tree := (.fork 10524 (.fork 10517 (.leaf ⟨2,4,4,2,3⟩ 0)
    (.fork 10523 (.leaf ⟨2,4,4,2,5⟩ 0)
    (.leaf ⟨2,4,4,3,3⟩ 0)))
    (.fork 10525 (.leaf ⟨2,4,4,3,4⟩ 0)
    (.fork 10579 (.leaf ⟨2,4,4,3,5⟩ 0)
    (.leaf ⟨2,4,5,2,3⟩ 0))))
theorem tab3LRL_ok : every (fun p => recompute 6 2 row2 p.1 == p.2) tab3LRL = true :=
  by decide +kernel
def tab3LRR : Tree := (.fork 10589 (.fork 10587 (.leaf ⟨2,4,5,2,5⟩ 0)
    (.fork 10588 (.leaf ⟨2,4,5,3,3⟩ 0)
    (.leaf ⟨2,4,5,3,4⟩ 0)))
    (.fork 11100 (.fork 11092 (.leaf ⟨2,4,5,3,5⟩ 0)
    (.leaf ⟨2,5,5,2,4⟩ 0))
    (.fork 14098 (.leaf ⟨2,5,5,3,4⟩ 0)
    (.leaf ⟨3,3,4,2,2⟩ 0))))
theorem tab3LRR_ok : every (fun p => recompute 6 2 row2 p.1 == p.2) tab3LRR = true :=
  by decide +kernel
def tab3LR : Tree := .fork 10581 tab3LRL tab3LRR
theorem tab3LR_ok : every (fun p => recompute 6 2 row2 p.1 == p.2) tab3LR = true :=
  by rw [tab3LR, every, Bool.and_eq_true]; exact ⟨tab3LRL_ok, tab3LRR_ok⟩
def tab3L : Tree := .fork 10515 tab3LL tab3LR
theorem tab3L_ok : every (fun p => recompute 6 2 row2 p.1 == p.2) tab3L = true :=
  by rw [tab3L, every, Bool.and_eq_true]; exact ⟨tab3LL_ok, tab3LR_ok⟩
def tab3RLL : Tree := (.fork 14164 (.fork 14116 (.leaf ⟨3,3,4,2,4⟩ 0)
    (.fork 14162 (.leaf ⟨3,3,4,4,4⟩ 0)
    (.leaf ⟨3,3,5,2,2⟩ 0)))
    (.fork 14180 (.leaf ⟨3,3,5,2,4⟩ 0)
    (.fork 14611 (.leaf ⟨3,3,5,4,4⟩ 0)
    (.leaf ⟨3,4,4,2,3⟩ 0))))
theorem tab3RLL_ok : every (fun p => recompute 6 2 row2 p.1 == p.2) tab3RLL = true :=
  by decide +kernel
def tab3RLR : Tree := (.fork 14675 (.fork 14613 (.leaf ⟨3,4,4,2,4⟩ 0)
    (.fork 14629 (.leaf ⟨3,4,4,2,5⟩ 0)
    (.leaf ⟨3,4,4,4,5⟩ 0)))
    (.fork 14676 (.leaf ⟨3,4,5,2,3⟩ 0)
    (.fork 14677 (.leaf ⟨3,4,5,2,4⟩ 0)
    (.leaf ⟨3,4,5,2,5⟩ 0))))
theorem tab3RLR_ok : every (fun p => recompute 6 2 row2 p.1 == p.2) tab3RLR = true :=
  by decide +kernel
def tab3RL : Tree := .fork 14612 tab3RLL tab3RLR
theorem tab3RL_ok : every (fun p => recompute 6 2 row2 p.1 == p.2) tab3RL = true :=
  by rw [tab3RL, every, Bool.and_eq_true]; exact ⟨tab3RLL_ok, tab3RLR_ok⟩
def tab3RRL : Tree := (.fork 15205 (.fork 15188 (.leaf ⟨3,4,5,4,5⟩ 0)
    (.fork 15204 (.leaf ⟨3,5,5,2,4⟩ 0)
    (.leaf ⟨3,5,5,4,4⟩ 0)))
    (.fork 18715 (.leaf ⟨3,5,5,4,5⟩ 0)
    (.fork 18717 (.leaf ⟨4,4,4,3,3⟩ 0)
    (.leaf ⟨4,4,4,3,5⟩ 0))))
theorem tab3RRL_ok : every (fun p => recompute 6 2 row2 p.1 == p.2) tab3RRL = true :=
  by decide +kernel
def tab3RRR : Tree := (.fork 18797 (.fork 18779 (.leaf ⟨4,4,4,5,5⟩ 0)
    (.fork 18781 (.leaf ⟨4,4,5,3,3⟩ 0)
    (.leaf ⟨4,4,5,3,5⟩ 0)))
    (.fork 19293 (.fork 19292 (.leaf ⟨4,4,5,5,5⟩ 0)
    (.leaf ⟨4,5,5,3,4⟩ 0))
    (.fork 23396 (.leaf ⟨4,5,5,3,5⟩ 0)
    (.leaf ⟨5,5,5,4,4⟩ 0))))
theorem tab3RRR_ok : every (fun p => recompute 6 2 row2 p.1 == p.2) tab3RRR = true :=
  by decide +kernel
def tab3RR : Tree := .fork 18733 tab3RRL tab3RRR
theorem tab3RR_ok : every (fun p => recompute 6 2 row2 p.1 == p.2) tab3RR = true :=
  by rw [tab3RR, every, Bool.and_eq_true]; exact ⟨tab3RRL_ok, tab3RRR_ok⟩
def tab3R : Tree := .fork 14693 tab3RL tab3RR
theorem tab3R_ok : every (fun p => recompute 6 2 row2 p.1 == p.2) tab3R = true :=
  by rw [tab3R, every, Bool.and_eq_true]; exact ⟨tab3RL_ok, tab3RR_ok⟩
def tab3 : Tree := .fork 14100 tab3L tab3R
theorem tab3_ok : every (fun p => recompute 6 2 row2 p.1 == p.2) tab3 = true :=
  by rw [tab3, every, Bool.and_eq_true]; exact ⟨tab3L_ok, tab3R_ok⟩
def row3 := readRow 6 3 tab3
theorem row3_ok : row3 = cap 6 3 :=
  check_row 6 2 row2 row2_ok tab3 tab3_ok
def tab4LLL : Tree := (.fork 5836 (.fork 5451 (.fork 5395 (.leaf ⟨1,2,4,1,3⟩ 5)
    (.leaf ⟨1,2,4,2,3⟩ 3))
    (.fork 5459 (.leaf ⟨1,2,5,1,3⟩ 1)
    (.leaf ⟨1,2,5,2,3⟩ 1)))
    (.fork 5898 (.fork 5844 (.leaf ⟨1,3,3,1,4⟩ 1)
    (.leaf ⟨1,3,3,2,4⟩ 1))
    (.fork 5900 (.leaf ⟨1,3,4,1,2⟩ 1)
    (.leaf ⟨1,3,4,1,4⟩ 1))))
theorem tab4LLL_ok : every (fun p => recompute 6 3 row3 p.1 == p.2) tab4LLL = true :=
  by decide +kernel
def tab4LLR : Tree := (.fork 5964 (.fork 5908 (.fork 5907 (.leaf ⟨1,3,4,2,2⟩ 1)
    (.leaf ⟨1,3,4,2,3⟩ 1))
    (.fork 5962 (.leaf ⟨1,3,4,2,4⟩ 1)
    (.leaf ⟨1,3,5,1,2⟩ 1)))
    (.fork 5971 (.fork 5970 (.leaf ⟨1,3,5,1,4⟩ 1)
    (.leaf ⟨1,3,5,2,2⟩ 1))
    (.fork 5972 (.leaf ⟨1,3,5,2,3⟩ 1)
    (.fork 6411 (.leaf ⟨1,3,5,2,4⟩ 1)
    (.leaf ⟨1,4,4,1,3⟩ 0)))))
theorem tab4LLR_ok : every (fun p => recompute 6 3 row3 p.1 == p.2) tab4LLR = true :=
  by decide +kernel
def tab4LL : Tree := .fork 5906 tab4LLL tab4LLR
theorem tab4LL_ok : every (fun p => recompute 6 3 row3 p.1 == p.2) tab4LL = true :=
  by rw [tab4LL, every, Bool.and_eq_true]; exact ⟨tab4LLL_ok, tab4LLR_ok⟩
def tab4LRL : Tree := (.fork 6483 (.fork 6421 (.fork 6419 (.leaf ⟨1,4,4,1,5⟩ 0)
    (.leaf ⟨1,4,4,2,3⟩ 0))
    (.fork 6475 (.leaf ⟨1,4,4,2,5⟩ 0)
    (.leaf ⟨1,4,5,1,3⟩ 0)))
    (.fork 6996 (.fork 6988 (.leaf ⟨1,4,5,2,3⟩ 0)
    (.leaf ⟨1,5,5,1,4⟩ 0))
    (.fork 9483 (.leaf ⟨1,5,5,2,4⟩ 0)
    (.fork 9499 (.leaf ⟨2,2,4,1,3⟩ 2)
    (.leaf ⟨2,2,4,3,3⟩ 0)))))
theorem tab4LRL_ok : every (fun p => recompute 6 3 row3 p.1 == p.2) tab4LRL = true :=
  by decide +kernel
def tab4LRR : Tree := (.fork 9994 (.fork 9932 (.fork 9563 (.leaf ⟨2,2,5,1,3⟩ 1)
    (.leaf ⟨2,2,5,3,3⟩ 0))
    (.fork 9948 (.leaf ⟨2,3,3,1,4⟩ 0)
    (.leaf ⟨2,3,3,3,4⟩ 0)))
    (.fork 9996 (.fork 9995 (.leaf ⟨2,3,4,1,2⟩ 0)
    (.leaf ⟨2,3,4,1,3⟩ 0))
    (.fork 10012 (.leaf ⟨2,3,4,1,4⟩ 0)
    (.fork 10058 (.leaf ⟨2,3,4,3,4⟩ 0)
    (.leaf ⟨2,3,5,1,2⟩ 0)))))
theorem tab4LRR_ok : every (fun p => recompute 6 3 row3 p.1 == p.2) tab4LRR = true :=
  by decide +kernel
def tab4LR : Tree := .fork 9547 tab4LRL tab4LRR
theorem tab4LR_ok : every (fun p => recompute 6 3 row3 p.1 == p.2) tab4LR = true :=
  by rw [tab4LR, every, Bool.and_eq_true]; exact ⟨tab4LRL_ok, tab4LRR_ok⟩
def tab4L : Tree := .fork 6413 tab4LL tab4LR
theorem tab4L_ok : every (fun p => recompute 6 3 row3 p.1 == p.2) tab4L = true :=
  by rw [tab4L, every, Bool.and_eq_true]; exact ⟨tab4LL_ok, tab4LR_ok⟩
def tab4RLL : Tree := (.fork 10509 (.fork 10076 (.fork 10060 (.leaf ⟨2,3,5,1,3⟩ 0)
    (.leaf ⟨2,3,5,1,4⟩ 0))
    (.fork 10507 (.leaf ⟨2,3,5,3,4⟩ 0)
    (.leaf ⟨2,4,4,1,3⟩ 0)))
    (.fork 10524 (.fork 10523 (.leaf ⟨2,4,4,1,5⟩ 0)
    (.leaf ⟨2,4,4,3,3⟩ 0))
    (.fork 10525 (.leaf ⟨2,4,4,3,4⟩ 0)
    (.leaf ⟨2,4,4,3,5⟩ 0))))
theorem tab4RLL_ok : every (fun p => recompute 6 3 row3 p.1 == p.2) tab4RLL = true :=
  by decide +kernel
def tab4RLR : Tree := (.fork 11100 (.fork 10588 (.fork 10587 (.leaf ⟨2,4,5,1,3⟩ 0)
    (.leaf ⟨2,4,5,3,3⟩ 0))
    (.fork 11084 (.leaf ⟨2,4,5,3,4⟩ 0)
    (.leaf ⟨2,5,5,1,4⟩ 0)))
    (.fork 14052 (.fork 14036 (.leaf ⟨2,5,5,3,4⟩ 0)
    (.leaf ⟨3,3,3,2,4⟩ 0))
    (.fork 14098 (.leaf ⟨3,3,3,4,4⟩ 0)
    (.fork 14100 (.leaf ⟨3,3,4,2,2⟩ 0)
    (.leaf ⟨3,3,4,2,4⟩ 0)))))
theorem tab4RLR_ok : every (fun p => recompute 6 3 row3 p.1 == p.2) tab4RLR = true :=
  by decide +kernel
def tab4RL : Tree := .fork 10571 tab4RLL tab4RLR
theorem tab4RL_ok : every (fun p => recompute 6 3 row3 p.1 == p.2) tab4RL = true :=
  by rw [tab4RL, every, Bool.and_eq_true]; exact ⟨tab4RLL_ok, tab4RLR_ok⟩
def tab4RRL : Tree := (.fork 14611 (.fork 14164 (.fork 14162 (.leaf ⟨3,3,4,4,4⟩ 0)
    (.leaf ⟨3,3,5,2,2⟩ 0))
    (.fork 14180 (.leaf ⟨3,3,5,2,4⟩ 0)
    (.leaf ⟨3,3,5,4,4⟩ 0)))
    (.fork 14613 (.fork 14612 (.leaf ⟨3,4,4,2,3⟩ 0)
    (.leaf ⟨3,4,4,2,4⟩ 0))
    (.fork 14629 (.leaf ⟨3,4,4,2,5⟩ 0)
    (.fork 14675 (.leaf ⟨3,4,4,4,5⟩ 0)
    (.leaf ⟨3,4,5,2,3⟩ 0)))))
theorem tab4RRL_ok : every (fun p => recompute 6 3 row3 p.1 == p.2) tab4RRL = true :=
  by decide +kernel
def tab4RRR : Tree := (.fork 18717 (.fork 15204 (.fork 15188 (.leaf ⟨3,4,5,2,4⟩ 0)
    (.leaf ⟨3,5,5,2,4⟩ 0))
    (.fork 18715 (.leaf ⟨3,5,5,4,4⟩ 0)
    (.leaf ⟨4,4,4,3,3⟩ 0)))
    (.fork 18779 (.fork 18733 (.leaf ⟨4,4,4,3,5⟩ 0)
    (.leaf ⟨4,4,4,5,5⟩ 0))
    (.fork 19292 (.leaf ⟨4,4,5,3,3⟩ 0)
    (.fork 23396 (.leaf ⟨4,5,5,3,4⟩ 0)
    (.leaf ⟨5,5,5,4,4⟩ 0)))))
theorem tab4RRR_ok : every (fun p => recompute 6 3 row3 p.1 == p.2) tab4RRR = true :=
  by decide +kernel
def tab4RR : Tree := .fork 14676 tab4RRL tab4RRR
theorem tab4RR_ok : every (fun p => recompute 6 3 row3 p.1 == p.2) tab4RR = true :=
  by rw [tab4RR, every, Bool.and_eq_true]; exact ⟨tab4RRL_ok, tab4RRR_ok⟩
def tab4R : Tree := .fork 14116 tab4RL tab4RR
theorem tab4R_ok : every (fun p => recompute 6 3 row3 p.1 == p.2) tab4R = true :=
  by rw [tab4R, every, Bool.and_eq_true]; exact ⟨tab4RL_ok, tab4RR_ok⟩
def tab4 : Tree := .fork 10059 tab4L tab4R
theorem tab4_ok : every (fun p => recompute 6 3 row3 p.1 == p.2) tab4 = true :=
  by rw [tab4, every, Bool.and_eq_true]; exact ⟨tab4L_ok, tab4R_ok⟩
def row4 := readRow 6 4 tab4
theorem row4_ok : row4 = cap 6 4 :=
  check_row 6 3 row3 row3_ok tab4 tab4_ok
def tab5LL : Tree := (.fork 1802 (.fork 1738 (.fork 1291 (.leaf ⟨0,2,3,1,3⟩ 6)
    (.leaf ⟨0,2,4,1,3⟩ 6))
    (.fork 1740 (.leaf ⟨0,3,3,1,2⟩ 1)
    (.leaf ⟨0,3,3,1,4⟩ 1)))
    (.fork 5315 (.fork 2315 (.leaf ⟨0,3,4,1,2⟩ 1)
    (.leaf ⟨0,4,4,1,3⟩ 0))
    (.fork 5331 (.leaf ⟨1,2,3,0,3⟩ 3)
    (.fork 5379 (.leaf ⟨1,2,3,2,3⟩ 1)
    (.leaf ⟨1,2,4,0,3⟩ 3)))))
theorem tab5LL_ok : every (fun p => recompute 6 4 row4 p.1 == p.2) tab5LL = true :=
  by decide +kernel
def tab5LR : Tree := (.fork 5844 (.fork 5828 (.fork 5826 (.leaf ⟨1,2,4,2,3⟩ 1)
    (.leaf ⟨1,3,3,0,2⟩ 1))
    (.fork 5842 (.leaf ⟨1,3,3,0,4⟩ 1)
    (.leaf ⟨1,3,3,2,2⟩ 1)))
    (.fork 5906 (.fork 5890 (.leaf ⟨1,3,3,2,4⟩ 1)
    (.leaf ⟨1,3,4,0,2⟩ 1))
    (.fork 5907 (.leaf ⟨1,3,4,2,2⟩ 1)
    (.fork 6403 (.leaf ⟨1,3,4,2,3⟩ 1)
    (.leaf ⟨1,4,4,0,3⟩ 0)))))
theorem tab5LR_ok : every (fun p => recompute 6 4 row4 p.1 == p.2) tab5LR = true :=
  by decide +kernel
def tab5L : Tree := .fork 5395 tab5LL tab5LR
theorem tab5L_ok : every (fun p => recompute 6 4 row4 p.1 == p.2) tab5L = true :=
  by rw [tab5L, every, Bool.and_eq_true]; exact ⟨tab5LL_ok, tab5LR_ok⟩
def tab5RL : Tree := (.fork 9499 (.fork 9419 (.fork 9371 (.leaf ⟨1,4,4,2,3⟩ 0)
    (.leaf ⟨2,2,2,3,3⟩ 0))
    (.fork 9483 (.leaf ⟨2,2,3,1,3⟩ 0)
    (.leaf ⟨2,2,4,1,3⟩ 0)))
    (.fork 9932 (.fork 9930 (.leaf ⟨2,2,4,3,3⟩ 0)
    (.leaf ⟨2,3,3,1,2⟩ 0))
    (.fork 9948 (.leaf ⟨2,3,3,1,4⟩ 0)
    (.fork 9994 (.leaf ⟨2,3,3,3,4⟩ 0)
    (.leaf ⟨2,3,4,1,2⟩ 0)))))
theorem tab5RL_ok : every (fun p => recompute 6 4 row4 p.1 == p.2) tab5RL = true :=
  by decide +kernel
def tab5RR : Tree := (.fork 14036 (.fork 10523 (.fork 10507 (.leaf ⟨2,3,4,1,3⟩ 0)
    (.leaf ⟨2,4,4,1,3⟩ 0))
    (.fork 14034 (.leaf ⟨2,4,4,3,3⟩ 0)
    (.leaf ⟨3,3,3,2,2⟩ 0)))
    (.fork 14098 (.fork 14052 (.leaf ⟨3,3,3,2,4⟩ 0)
    (.leaf ⟨3,3,3,4,4⟩ 0))
    (.fork 14611 (.leaf ⟨3,3,4,2,2⟩ 0)
    (.fork 18715 (.leaf ⟨3,4,4,2,3⟩ 0)
    (.leaf ⟨4,4,4,3,3⟩ 0)))))
theorem tab5RR_ok : every (fun p => recompute 6 4 row4 p.1 == p.2) tab5RR = true :=
  by decide +kernel
def tab5R : Tree := .fork 9995 tab5RL tab5RR
theorem tab5R_ok : every (fun p => recompute 6 4 row4 p.1 == p.2) tab5R = true :=
  by rw [tab5R, every, Bool.and_eq_true]; exact ⟨tab5RL_ok, tab5RR_ok⟩
def tab5 : Tree := .fork 6419 tab5L tab5R
theorem tab5_ok : every (fun p => recompute 6 4 row4 p.1 == p.2) tab5 = true :=
  by rw [tab5, every, Bool.and_eq_true]; exact ⟨tab5L_ok, tab5R_ok⟩
def row5 := readRow 6 5 tab5
theorem row5_ok : row5 = cap 6 5 :=
  check_row 6 4 row4 row4_ok tab5 tab5_ok
def tab6L : Tree := (.fork 4754 (.fork 1227 (.leaf ⟨0,2,2,1,2⟩ 7)
    (.fork 1738 (.leaf ⟨0,2,3,1,3⟩ 7)
    (.leaf ⟨0,3,3,1,2⟩ 1)))
    (.fork 5315 (.fork 5250 (.leaf ⟨1,1,2,2,2⟩ 1)
    (.leaf ⟨1,2,2,0,2⟩ 1))
    (.fork 5331 (.leaf ⟨1,2,3,0,3⟩ 1)
    (.leaf ⟨1,2,3,2,3⟩ 1))))
theorem tab6L_ok : every (fun p => recompute 6 5 row5 p.1 == p.2) tab6L = true :=
  by decide +kernel
def tab6R : Tree := (.fork 9371 (.fork 5842 (.leaf ⟨1,3,3,0,2⟩ 1)
    (.fork 9353 (.leaf ⟨1,3,3,2,2⟩ 1)
    (.leaf ⟨2,2,2,1,1⟩ 0)))
    (.fork 9930 (.fork 9419 (.leaf ⟨2,2,2,3,3⟩ 0)
    (.leaf ⟨2,2,3,1,3⟩ 0))
    (.fork 14034 (.leaf ⟨2,3,3,1,2⟩ 0)
    (.leaf ⟨3,3,3,2,2⟩ 0))))
theorem tab6R_ok : every (fun p => recompute 6 5 row5 p.1 == p.2) tab6R = true :=
  by decide +kernel
def tab6 : Tree := .fork 5826 tab6L tab6R
theorem tab6_ok : every (fun p => recompute 6 5 row5 p.1 == p.2) tab6 = true :=
  by rw [tab6, every, Bool.and_eq_true]; exact ⟨tab6L_ok, tab6R_ok⟩
def row6 := readRow 6 6 tab6
theorem row6_ok : row6 = cap 6 6 :=
  check_row 6 5 row5 row5_ok tab6 tab6_ok
def tab7 : Tree := (.fork 4754 (.fork 1162 (.leaf ⟨0,1,1,1,1⟩ 8)
    (.fork 4673 (.leaf ⟨0,2,2,1,2⟩ 8)
    (.leaf ⟨1,1,1,0,1⟩ 1)))
    (.fork 5250 (.leaf ⟨1,1,2,2,2⟩ 1)
    (.fork 9353 (.leaf ⟨1,2,2,0,2⟩ 1)
    (.leaf ⟨2,2,2,1,1⟩ 0))))
theorem tab7_ok : every (fun p => recompute 6 6 row6 p.1 == p.2) tab7 = true :=
  by decide +kernel
def row7 := readRow 6 7 tab7
theorem row7_ok : row7 = cap 6 7 :=
  check_row 6 6 row6 row6_ok tab7 tab7_ok
def tab8 : Tree := (.fork 585 (.leaf ⟨0,0,0,0,0⟩ 9)
    (.fork 4673 (.leaf ⟨0,1,1,1,1⟩ 9)
    (.leaf ⟨1,1,1,0,1⟩ 1)))
theorem tab8_ok : every (fun p => recompute 6 7 row7 p.1 == p.2) tab8 = true :=
  by decide +kernel
def row8 := readRow 6 8 tab8
theorem row8_ok : row8 = cap 6 8 :=
  check_row 6 7 row7 row7_ok tab8 tab8_ok
def tab9 : Tree := (.leaf ⟨0,0,0,0,0⟩ 10)
theorem tab9_ok : every (fun p => recompute 6 8 row8 p.1 == p.2) tab9 = true :=
  by decide +kernel
def row9 := readRow 6 9 tab9
theorem row9_ok : row9 = cap 6 9 :=
  check_row 6 8 row8 row8_ok tab9 tab9_ok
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
  | u => cap 6 u
theorem exact_bounds (u : Nat) : bounds u = cap 6 u := by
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
  | _+10 => rfl
#print axioms exact_bounds
end SAIL.Lawrence.Finite.Kernel.R6
