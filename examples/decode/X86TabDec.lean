import InLean
import X86TabData

/-!
What the contract of `x86_decode_one` says. `decOne` is the last of its 24 definitions; `X86Tab.lean` shows that it finds the row of `x86.tab` that the bytes belong to.
-/

namespace X86Tab

/-- The answer of the decoder: which row, which way to write it, what the processor must have, and how many bytes. -/
def packRes (rid wid need n : Nat) : Nat :=
  rid * 65536 + wid * 256 + need * 16 + n

definitions_of (include_str "orders/wuooy4dnwttl7ndnqmwxsnmxkodaa2o4vpdeixsaef4fjzw3ugfq.acc") "f0 isNopTail9 f4 packRes f13 decLit66 f14 decLit f1 rdU32LE f2 parseDisp f3 parseMem f9 decLegM1P66 f8 decLegM1P0 f7 decLegM23 f16 decLegNomod f5 decLegW0M0 f15 decLegW1Mem f10 decLegW1Reg f17 decLegacyAfterRex f18 decLegacyAfterPp f19 decLegacy f11 decVexReg f6 decVexMem f12 decVex f21 decEvexReg f20 decEvexMem f22 decEvex f23 decOne"

end X86Tab
