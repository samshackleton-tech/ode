"""The prover's talk with `odeprove` (ProveMain.lean): what the verifier says of a proof that grows and shrinks.

    s = Session(statement_path, head_lines, name)
    s.ask(lines)        replay head_lines + more items for NAME, the head's final section
    s.close()

`odeprove` keeps a process waiting at the end of every batch of lines it was given, so asking about a
proof that begins as the last one did costs only the lines that are new. The session keeps the batches
given; for a new question it goes back to the last batch the new lines still begin with and sends the rest.
After DEPTH batches the session frees the checkpoints by starting again from the lines so far.
Nobody relies on this: the finished proof is given to `accord-verify-lean`."""
import os, subprocess, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
EXE = os.path.join(HERE, ".lake", "build", "bin", "odeprove")
import statement
TABLE = statement.TABLES["x86-64"]         # (a statement of functions for AArch64 is given AArch64's table: statement.table_for)
DEPTH = 100000


def whole(lines):
    """Do these lines end on a complete proof item (not a bare `d` row definition)?"""
    last = next((l for l in reversed(lines) if l.strip(' ')), '')
    return last.split()[:1] != ["d"]


class Session:
    def __init__(self, statement_path, head, name, only=False, with_pc=False):
        if not os.path.exists(EXE):
            raise SystemExit(f"prove: {EXE} is not built: `lake build odeprove` in proof-core")
        self.statement, self.head, self.name = statement_path, list(head), name
        self.only, self.with_pc = only, with_pc
        self.sent, self.begun, self.p = 0, 0, None
        last = next((l.split() for l in reversed(self.head) if l.lstrip(' ').startswith('for ')), [])
        if last != ['for', name]:
            raise ValueError('the proof head must end in the requested function')
        # Track any `d` rows already defined in the tail `for name` section of `self.head`.
        self._head_dict = {}
        for l in self.head:
            if l.lstrip(' ').startswith('for '):
                self._head_dict.clear()
            elif l.startswith('d '):
                r_str = l[2:]
                if r_str not in self._head_dict:
                    self._head_dict[r_str] = len(self._head_dict)
        self.begin([])

    def begin(self, base):
        """A new `odeprove`, the lines `base` of NAME's part being in what it starts from."""
        base = statement.encode_proof_lines(base, self._head_dict)
        text = statement.record_text(self.head + base)
        # Replaying an extension from a file must not move it into a new
        # section (which --only could skip) or alter the fixed declarations.
        for line in base:
            tag = line.lstrip(' ').partition(' ')[0]
            if tag and tag not in statement.ITEM_TAGS:
                raise ValueError('only proof items may follow the proof head')
        table = statement.table_for(self.statement)
        self.close()
        self.base, self.batches, self.said = list(base), [], []
        self.begun += 1
        cmd = [EXE] + (["--only"] if self.only else []) + (["--with-pc"] if self.with_pc else [])
        # Job.readPair consumes the entire head before the first reply.
        # Keep it beside the generated statement and only for that exchange.
        folder = os.path.dirname(os.path.abspath(self.statement))
        with tempfile.NamedTemporaryFile('w', dir=folder, encoding='utf-8', newline='\n', suffix='.head') as f:
            f.write(text)
            f.flush()
            cmd.extend([table, self.statement, f.name, self.name])
            self.p = subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE)
            self.first, more = self.read()
        if not more: self.close()                    # nothing waits: what it starts from is refused, or shows everything

    def read(self):
        """What was said, and whether a process now waits at the end of the lines given."""
        said = []
        while True:
            l = self.p.stdout.readline().decode('utf-8')
            if l == "": raise RuntimeError("odeprove ended: " + "".join(said)[-300:])
            if l in (".more\n", ".end\n"): return "".join(said), l == ".more\n"
            said.append(l)

    def ask(self, lines):
        lines = statement.encode_proof_lines(lines, self._head_dict)
        if not whole(lines): raise ValueError("the lines end inside an arithmetic proof")
        if lines[:len(self.base)] != self.base: self.begin([])
        if self.p is None:
            # A complete head says nothing about any further records.
            if lines != self.base: self.begin(lines)
            return self.first
        keep, at = 0, len(self.base)                 # the batches the new lines begin with
        for b in self.batches:
            if lines[at:at + len(b)] != b: break
            keep, at = keep + 1, at + len(b)
        for _ in self.batches[keep:]:
            self.p.stdin.write(b"back\n"); self.p.stdin.flush()
            if self.p.stdout.readline() != b".back\n": raise RuntimeError("odeprove did not go back")
        del self.batches[keep:], self.said[keep:]
        new = lines[at:]
        if not new: return self.said[-1] if self.said else self.first
        request = f"lines {len(new)}\n" + statement.record_text(new)
        self.p.stdin.write(request.encode('utf-8')); self.p.stdin.flush()
        self.sent += len(new)
        said, more = self.read()
        if more:
            self.batches.append(new); self.said.append(said)
            if len(self.batches) > DEPTH: self.begin(lines)
        return said

    def alike(self, lines):
        """Of the reads known where these lines end, those that are of one place there and have two unknowns: for each two the item before which
        `t alike` would stand, and its row."""
        self.ask(lines)
        if self.p is None: return []
        self.p.stdin.write(b"alike\n"); self.p.stdin.flush()
        found = []
        while True:
            l = self.p.stdout.readline().decode().strip()
            if not l: raise RuntimeError("odeprove ended")
            if l == ".alike": return found
            _, item, row = l.split(None, 2)
            found.append((int(item), row))

    def close(self):
        if self.p is not None:
            self.p.stdin.close(); self.p.stdout.close(); self.p.wait(); self.p = None
