import Replay
import Caps7
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32000
namespace SAIL.Lawrence.Finite.Kernel.R7.N11
def c : Case := ⟨7,10,56,50⟩
def layer0 := reference c 0
theorem ok0 : layer0 = reference c 0 := rfl
def hints1 : List Entry := [
  (.flat,[(⟨5,5,5,5,5⟩,10),(⟨5,5,6,5,5⟩,36)],⟨true,1,0,0⟩),
  (.second,[(⟨5,5,5,5,5⟩,10),(⟨5,5,6,5,5⟩,30)],⟨true,0,0,1⟩),
  (.first,[(⟨5,5,5,5,5⟩,7),(⟨5,5,6,5,5⟩,36)],⟨true,0,1,0⟩),
  (.first,[(⟨5,5,5,5,5⟩,7),(⟨5,5,5,5,6⟩,2),(⟨5,5,6,5,5⟩,34)],⟨true,0,1,0⟩),
  (.first,[(⟨5,5,5,5,5⟩,7),(⟨5,5,5,5,6⟩,1),(⟨5,5,6,5,5⟩,35)],⟨true,0,1,0⟩)]
def layer1 := tier c 1 hints1
theorem ok1 : layer1 = reference c 1 :=
  checked_tier 7 bounds c 0 layer0 hints1 rfl exact_bounds (by decide) ok0 (by decide +kernel)
def hints2 : List Entry := [
  (.flat,[(⟨4,4,4,4,4⟩,1),(⟨4,4,5,4,4⟩,8),(⟨4,4,6,4,4⟩,7),(⟨4,4,6,4,5⟩,21)],⟨true,2,0,0⟩),
  (.second,[(⟨4,4,4,4,4⟩,1),(⟨4,4,5,4,4⟩,8),(⟨4,4,6,4,4⟩,7),(⟨4,4,6,4,5⟩,15)],⟨true,0,0,2⟩),
  (.first,[(⟨4,4,5,4,4⟩,7),(⟨4,4,5,4,5⟩,2),(⟨4,4,6,4,4⟩,5),(⟨4,4,6,4,5⟩,20)],⟨true,0,2,0⟩),
  (.first,[(⟨4,4,5,4,4⟩,7),(⟨4,5,5,4,4⟩,2),(⟨4,4,6,4,4⟩,5),(⟨4,4,6,4,5⟩,22)],⟨true,0,2,0⟩),
  (.first,[(⟨4,4,4,4,5⟩,1),(⟨4,4,5,4,4⟩,6),(⟨4,5,5,4,4⟩,1),(⟨4,4,5,4,5⟩,1),(⟨4,4,6,4,4⟩,6),(⟨4,4,6,4,5⟩,20)],⟨true,0,2,0⟩),
  (.first,[(⟨4,4,4,4,5⟩,1),(⟨4,4,5,4,4⟩,6),(⟨4,5,5,4,4⟩,2),(⟨4,4,6,4,4⟩,6),(⟨4,4,6,4,5⟩,21)],⟨true,0,2,0⟩),
  (.first,[(⟨4,4,5,4,4⟩,7),(⟨4,5,5,4,4⟩,1),(⟨4,4,5,4,5⟩,1),(⟨4,4,6,4,4⟩,5),(⟨4,4,6,4,5⟩,21)],⟨true,0,2,0⟩)]
def layer2 := tier c 2 hints2
theorem ok2 : layer2 = reference c 2 :=
  checked_tier 7 bounds c 1 layer1 hints2 rfl exact_bounds (by decide) ok1 (by decide +kernel)
def hints3 : List Entry := [
  (.flat,[(⟨3,3,4,3,3⟩,1),(⟨3,3,5,3,3⟩,1),(⟨3,3,5,3,4⟩,6),(⟨3,4,5,3,5⟩,3),(⟨3,4,6,3,3⟩,6),(⟨3,4,6,3,5⟩,12)],⟨true,4,0,0⟩),
  (.second,[(⟨3,3,4,3,3⟩,1),(⟨3,3,5,3,3⟩,1),(⟨3,3,5,3,4⟩,6),(⟨3,4,5,3,5⟩,3),(⟨3,4,6,3,3⟩,6),(⟨3,4,6,3,5⟩,6)],⟨true,0,0,4⟩),
  (.first,[(⟨3,3,4,3,4⟩,1),(⟨3,4,5,3,3⟩,1),(⟨3,3,5,3,4⟩,5),(⟨3,4,5,3,4⟩,1),(⟨3,4,5,3,5⟩,3),(⟨3,4,6,3,3⟩,5),(⟨3,4,6,3,4⟩,1),(⟨3,4,6,3,5⟩,11)],⟨true,0,4,0⟩),
  (.first,[(⟨3,4,4,3,3⟩,1),(⟨3,3,5,3,4⟩,6),(⟨3,4,5,3,4⟩,1),(⟨3,4,5,3,5⟩,3),(⟨3,4,6,3,3⟩,5),(⟨3,4,6,3,4⟩,1),(⟨3,4,6,3,5⟩,11)],⟨true,0,4,0⟩),
  (.first,[(⟨3,3,4,3,4⟩,1),(⟨3,4,5,3,3⟩,1),(⟨3,3,5,3,4⟩,5),(⟨3,3,5,4,4⟩,1),(⟨3,4,5,3,5⟩,3),(⟨3,4,6,3,3⟩,5),(⟨3,4,6,3,5⟩,12)],⟨true,0,4,0⟩),
  (.first,[(⟨3,4,4,3,3⟩,1),(⟨3,3,5,3,4⟩,6),(⟨3,3,5,4,4⟩,1),(⟨3,4,5,3,5⟩,3),(⟨3,4,6,3,3⟩,5),(⟨3,4,6,3,5⟩,12)],⟨true,0,4,0⟩)]
def layer3 := tier c 3 hints3
theorem ok3 : layer3 = reference c 3 :=
  checked_tier 7 bounds c 2 layer2 hints3 rfl exact_bounds (by decide) ok2 (by decide +kernel)
def hints4 : List Entry := [
  (.flat,[(⟨2,2,4,2,3⟩,1),(⟨2,4,4,3,5⟩,3),(⟨2,3,5,2,2⟩,1),(⟨2,4,5,2,3⟩,2),(⟨2,3,5,2,4⟩,5),(⟨2,4,5,3,4⟩,1),(⟨2,4,5,3,5⟩,3),(⟨2,4,6,2,3⟩,3),(⟨2,4,6,3,5⟩,3)],⟨true,8,0,8⟩),
  (.first,[(⟨2,3,4,2,3⟩,1),(⟨2,4,4,3,5⟩,3),(⟨2,3,5,2,3⟩,1),(⟨2,4,5,2,3⟩,2),(⟨2,3,5,2,4⟩,4),(⟨2,3,5,3,4⟩,1),(⟨2,4,5,3,4⟩,1),(⟨2,4,5,2,5⟩,1),(⟨2,4,5,3,5⟩,2),(⟨2,4,6,2,3⟩,2),(⟨2,4,6,3,5⟩,3)],⟨true,0,8,0⟩),
  (.first,[(⟨2,3,4,2,3⟩,1),(⟨2,4,4,3,5⟩,3),(⟨2,3,5,2,3⟩,1),(⟨2,4,5,2,3⟩,2),(⟨2,3,5,2,4⟩,4),(⟨3,3,5,2,4⟩,1),(⟨2,4,5,3,4⟩,1),(⟨2,4,5,3,5⟩,3),(⟨2,4,6,2,3⟩,2),(⟨2,4,6,3,3⟩,1),(⟨2,4,6,2,5⟩,1),(⟨2,4,6,3,5⟩,2)],⟨true,0,8,0⟩),
  (.first,[(⟨2,2,4,3,3⟩,1),(⟨2,4,4,2,5⟩,1),(⟨2,4,4,3,5⟩,2),(⟨3,3,5,2,2⟩,1),(⟨2,4,5,2,3⟩,2),(⟨2,3,5,2,4⟩,5),(⟨2,4,5,3,4⟩,1),(⟨2,4,5,3,5⟩,3),(⟨2,4,6,2,3⟩,3),(⟨2,4,6,3,5⟩,3)],⟨true,0,8,0⟩)]
def layer4 := tier c 4 hints4
theorem ok4 : layer4 = reference c 4 :=
  checked_tier 7 bounds c 3 layer3 hints4 rfl exact_bounds (by decide) ok3 (by decide +kernel)
def hints5 : List Entry := [
  (.flat,[(⟨1,2,4,1,3⟩,1),(⟨2,4,4,1,3⟩,2),(⟨2,4,4,3,3⟩,1),(⟨1,3,4,2,4⟩,2),(⟨2,3,4,3,4⟩,1),(⟨2,4,4,3,5⟩,3),(⟨1,3,5,1,2⟩,1),(⟨2,4,5,1,3⟩,2),(⟨1,3,5,2,4⟩,2),(⟨2,4,5,3,4⟩,1)],⟨true,16,0,16⟩),
  (.first,[(⟨1,2,4,2,3⟩,1),(⟨2,4,4,1,3⟩,2),(⟨2,4,4,3,3⟩,1),(⟨1,3,4,1,4⟩,1),(⟨1,3,4,2,4⟩,1),(⟨2,3,4,3,4⟩,1),(⟨2,4,4,3,5⟩,3),(⟨2,3,5,1,2⟩,1),(⟨1,4,5,1,3⟩,1),(⟨2,4,5,1,3⟩,1),(⟨1,3,5,2,4⟩,2),(⟨2,4,5,3,4⟩,1)],⟨true,0,16,0⟩),
  (.first,[(⟨2,2,4,1,3⟩,1),(⟨1,4,4,1,3⟩,1),(⟨2,4,4,1,3⟩,1),(⟨2,4,4,3,3⟩,1),(⟨1,3,4,2,4⟩,2),(⟨2,3,4,3,4⟩,1),(⟨2,4,4,3,5⟩,3),(⟨1,3,5,2,2⟩,1),(⟨2,4,5,1,3⟩,2),(⟨1,3,5,1,4⟩,1),(⟨1,3,5,2,4⟩,1),(⟨2,4,5,3,4⟩,1)],⟨true,0,16,0⟩)]
def layer5 := tier c 5 hints5
theorem ok5 : layer5 = reference c 5 :=
  checked_tier 7 bounds c 4 layer4 hints5 rfl exact_bounds (by decide) ok4 (by decide +kernel)
def hints6 : List Entry := [
  (.flat,[(⟨1,3,3,2,4⟩,2),(⟨2,3,3,3,4⟩,1),(⟨1,3,4,0,2⟩,1),(⟨0,2,4,1,3⟩,1),(⟨2,2,4,3,3⟩,1),(⟨2,3,4,1,3⟩,1),(⟨1,3,4,2,3⟩,1),(⟨2,4,4,1,3⟩,2),(⟨2,4,4,3,3⟩,1)],⟨true,32,0,32⟩),
  (.first,[(⟨1,3,3,2,4⟩,2),(⟨2,3,3,3,4⟩,1),(⟨0,3,4,1,2⟩,1),(⟨1,2,4,0,3⟩,1),(⟨2,2,4,3,3⟩,1),(⟨2,3,4,1,3⟩,1),(⟨1,3,4,2,3⟩,1),(⟨2,4,4,1,3⟩,2),(⟨2,4,4,3,3⟩,1)],⟨true,0,32,0⟩)]
def layer6 := tier c 6 hints6
theorem ok6 : layer6 = reference c 6 :=
  checked_tier 7 bounds c 5 layer5 hints6 rfl exact_bounds (by decide) ok5 (by decide +kernel)
def hints7 : List Entry := [
  (.flat,[(⟨2,2,2,3,3⟩,1),(⟨1,3,3,0,2⟩,1),(⟨2,3,3,1,2⟩,1),(⟨1,3,3,2,2⟩,1),(⟨0,2,3,1,3⟩,1),(⟨2,2,3,1,3⟩,1),(⟨1,2,3,2,3⟩,1)],⟨true,64,64,64⟩)]
def layer7 := tier c 7 hints7
theorem ok7 : layer7 = reference c 7 :=
  checked_tier 7 bounds c 6 layer6 hints7 rfl exact_bounds (by decide) ok6 (by decide +kernel)
def hints8 : List Entry := [
  (.flat,[(⟨2,2,2,1,1⟩,1),(⟨1,1,2,2,2⟩,1),(⟨1,2,2,0,2⟩,1),(⟨0,2,2,1,2⟩,1)],⟨true,128,128,128⟩)]
def layer8 := tier c 8 hints8
theorem ok8 : layer8 = reference c 8 :=
  checked_tier 7 bounds c 7 layer7 hints8 rfl exact_bounds (by decide) ok7 (by decide +kernel)
def hints9 : List Entry := [
  (.flat,[(⟨1,1,1,0,1⟩,1),(⟨0,1,1,1,1⟩,1)],⟨true,256,256,256⟩)]
def layer9 := tier c 9 hints9
theorem ok9 : layer9 = reference c 9 :=
  checked_tier 7 bounds c 8 layer8 hints9 rfl exact_bounds (by decide) ok8 (by decide +kernel)
def hints10 : List Entry := [
  (.flat,[(⟨0,0,0,0,0⟩,1)],⟨true,256,256,256⟩)]
def layer10 := tier c 10 hints10
theorem ok10 : layer10 = reference c 10 :=
  checked_tier 7 bounds c 9 layer9 hints10 rfl exact_bounds (by decide) ok9 (by decide +kernel)
theorem checked : Verified c :=
  checked_root c layer10 ok10 (by decide +kernel)
theorem base : Result 7 11 :=
  conclude 7 11 (by unfold inScope; omega) checked
#print axioms base
end SAIL.Lawrence.Finite.Kernel.R7.N11
