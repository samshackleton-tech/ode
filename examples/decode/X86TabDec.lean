import InLean
import X86TabData

/-!
What the contract of `x86_decode_one` says. `decOne` is the last of its 24 definitions; `X86Tab.lean` shows that it finds the row of `x86.tab` that the bytes belong to.
-/

namespace X86Tab

/-- The answer of the decoder: which row, which way to write it, what the processor must have, and how many bytes. -/
def packRes (rid wid need n : Nat) : Nat :=
  rid * 65536 + wid * 256 + need * 16 + n

definitions_of (include_str "orders/bucudspys4owqfptipcosogihz5q2kq3db2pvuukljnpihwmieza.acc") "f0 isNopTail9 f4 packRes f12 decLit66 f13 decLit f1 rdU32LE f2 parseDisp f3 parseMem f8 decLegM1P66 f14 decLegM1P0 f9 decLegM23 f15 decLegNomod f6 decLegW0M0 f16 decLegW1Mem f10 decLegW1Reg f17 decLegacyAfterRex f21 decLegacyAfterPp f22 decLegacy f11 decVexReg f5 decVexMem f18 decVex f19 decEvexReg f7 decEvexMem f20 decEvex f23 decOne"

end X86Tab
