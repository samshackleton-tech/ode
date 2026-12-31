"""Fresh readers say what contracts in the Accord language mean, with no explanation of the language.

    python3 paper/EXPERIMENTS/accord_readers.py OUT.json               (needs a model key; about 30 calls)
    python3 paper/EXPERIMENTS/accord_readers.py OUT.json REPORT.txt    (the readers have the report)
"""
import concurrent.futures, json, os, re, sys
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, "paper"))
MODELS = ["anthropic/claude-sonnet-5.5", "openai/gpt-5-mini", "deepseek/deepseek-v3.2", "mistralai/devstral-2512", "qwen/qwen3-coder-30b-a3b-instruct"]
ROLES = {"auditor": "a security auditor who reads C and assembly", "user": "somebody who wants to use a program and needs to be sure what it does; you know a little Python",
         "coder": "a programmer who knows Rust and Python and is new to specifications"}
SHOWN = ["find", "add_into", "choose", "varint", "adler32", "counter", "copy", "tickets", "editor"]
SUFFIX = {"find": [("every i in 0..<index has a[i] != b", "a[i] != b for every i in 0..<index")],
  "tickets": [("every c in net.connections has len(c.sent) <= 8", "len(c.sent) <= 8 for every c in net.connections"),
    ("every i in 0..<len(net.connections) has every j in 0..<i has\n        if len(net.connections[i].sent) = 8 then net.connections[i].sent != net.connections[j].sent",
     "(if len(net.connections[i].sent) = 8 then net.connections[i].sent != net.connections[j].sent)\n        for every j in 0..<i for every i in 0..<len(net.connections)")],
  "editor": [('every c in net.connections has c.host = "updates.example.com"', 'c.host = "updates.example.com" for every c in net.connections'),
    ("every c in net.connections has\n        len(c.sent) <= len(question) and c.sent = question[0..<len(c.sent)]",
     "(len(c.sent) <= len(question) and c.sent = question[0..<len(c.sent)])\n        for every c in net.connections")],
  "adler32": [("every byte in storage has byte = 0", "byte = 0 for every byte in storage")]}
Q = [  # name, question, the right answer
 ("find_absent", "find: a is [7, 9, 9] and b is 4. What is index?", "3"),
 ("find_first", "find: a is [7, 9, 9] and b is 9. What is index?", "1"),
 ("find_time", "find: may somebody who times the code learn something about the contents of a?", "yes"),
 ("find_stack", "find: may the code use 8 bytes of stack?", "no"),
 ("find_write", "find: may the code write to a?", "no"),
 ("add_wrap", "add_into: before the call acc[0] is 4294967295 and x[0] is 1. What is acc[0] afterwards?", "0"),
 ("choose_time", "choose: may the time it takes depend on c?", "no"),
 ("choose_other", "choose: may r afterwards be equal to neither x nor y?", "no"),
 ("varint_value", "varint: src is [172, 2, 9]. What is value[0] afterwards?", "300"),
 ("varint_fail", "varint: src is [128]. What is used?", "-1"),
 ("varint_open", "varint: src is [128]. Does the contract say what value[0] is afterwards?", "no"),
 ("adler_keep", "adler32: may the procedure `value` change input?", "no"),
 ("adler_wipe", "adler32: after `wipe`, may a caller call `value` on the same object?", "no"),
 ("counter_same", "counter: count is 5 and two threads call `next` at the same time. May both get the ticket 5?", "no"),
 ("counter_wrap", "counter: count is 18446744073709551615 (2**64 - 1). What is count after one call of `next`?", "0"),
 ("copy_part", "copy: the input is \"hello\". The program is killed while it runs. May the output at that moment be \"hel\"?", "yes"),
 ("copy_wrong", "copy: the same, but may the output at that moment be \"elo\"?", "no"),
 ("copy_fail", "copy: the program returns status 1. May the output nevertheless be all of the input?", "yes"),
 ("copy_file", "copy: may the program open some other file?", "no"),
 ("tickets_same", "tickets: may two connections both have been sent the same complete ticket of 8 bytes?", "no"),
 ("tickets_all", "tickets: does the contract promise that every connection gets a ticket in the end?", "no"),
 ("editor_send", "editor: may the program send the text of a document over the network?", "no"),
 ("editor_harm", "editor: does the contract promise that the program never damages a document?", "no"),
 ("editor_often", "editor: could the program pass on a little information by whether and when it connects, without breaking the contract?", "yes"),
 ("range", "Is 3 one of the members of 0..<3?", "no"),
 ("two_right", "find: may two correct implementations return different values of index for the same a and b?", "no"),
]
def ask(job):
    import cold_edit
    model, role, order, sources = job
    system = "You are %s. You have never seen this language before. Read each contract as it stands and answer only from what it says." % ROLES[role]
    user = "Here are some contracts. Each says what a piece of code does.\n\n" + sources + "\n\nAnswer each question with one word or number.\n\n" \
        + "\n".join("%s: %s" % (n, q) for n, q, _ in Q) + "\n\nThen say which line was hardest to understand, and what you guessed it means.\n" \
        + 'Reply with one JSON object and nothing else: {"answers": {"<name>": "<answer>", ...}, "hardest": "<line>", "guess": "<meaning>", "unclear": ["<other things that were not clear>"]}'
    for attempt in range(2):
        try:
            reply, usage = cold_edit.call_openrouter(system, user, model, cold_edit.load_openrouter_key(), max_tokens=9000, effort="low")
            return {"model": model, "role": role, "order": order, **json.loads(re.search(r"\{.*\}", reply, re.S)[0])}
        except Exception as x: err = repr(x)[:300]
    return {"model": model, "role": role, "order": order, "error": err}
def main(out, report_text=None):
    jobs = []
    if report_text:
        MODELS[1], MODELS[3] = "google/gemini-3.8-flash", "mistralai/mistral-large-4-0"
    for order in ("first",) if report_text else ("first", "last"):
        text = []
        for n in SHOWN:
            with open(os.path.join(ROOT, "paper", "examples", "accord-language", n + ".acc")) as f: s = f.read()
            for a, b in SUFFIX.get(n, []) if order == "last" else []:
                assert s.count(a) == 1, (n, a); s = s.replace(a, b)
            text.append("--- %s ---\n%s" % (n, re.sub(r"@(\w+)", lambda m: "<ID of the contract of %s>" % m[1], s)))
        if report_text:
            with open(report_text) as f: text = ["The report on the language:\n\n" + f.read() + "\n\nThe contracts:\n"] + text
        jobs += [(m, r, order, "\n".join(text)) for m in MODELS for r in ROLES]
    with concurrent.futures.ThreadPoolExecutor(15) as ex: got = list(ex.map(ask, jobs))
    with open(out, "w") as f: json.dump(got, f, indent=1)
    report(got)
def norm(a): return re.sub(r"[^a-z0-9-]", "", str(a).lower())
def report(got):
    good = [g for g in got if "answers" in g]; print(len(good), "of", len(got), "readers answered")
    for g in got:
        if "error" in g: print("  no answer:", g["model"], g["role"], g["order"], g["error"][:120])
    for n, q, a in Q:
        r = {o: [norm(g["answers"].get(n)) == a for g in good if g["order"] == o] for o in ("first", "last")}
        wrong = sorted({str(g["answers"].get(n)) for g in good if norm(g["answers"].get(n)) != a})
        print("%-13s %2d/%2d  %2d/%2d  %s" % (n, sum(r["first"]), len(r["first"]), sum(r["last"]), len(r["last"]), wrong or ""))
if __name__ == "__main__": main(*sys.argv[1:])
