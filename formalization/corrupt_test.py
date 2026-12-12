"""Send a corrupted copy of the exported proof directly to Nanoda on stdin."""
import json, subprocess
from pathlib import Path
config = json.loads(Path('nanoda.json').read_text(encoding="utf-8-sig"))
config.pop('export_file_path')
config.update(use_stdin=True,pp_declars=[],pp_to_stdout=False)
Path("negative.json").write_text(json.dumps(config),encoding="utf-8")
proof=Path("complete.ndjson").read_bytes().splitlines(keepends=True)
names={0:""}
for i,line in enumerate(proof):
    if b'"in":' in line and b'"str":' in line:
        obj=json.loads(line)
        if "in" in obj and "str" in obj:
            v=obj["str"]
            names[obj["in"]]=(names.get(v["pre"],"?")+"."+v["str"]).lstrip(".")
    if line.startswith(b'{"thm":'):
        obj=json.loads(line)
        if names.get(obj["thm"]["name"])=="Circular.fixed":
            th=obj["thm"]
            print("Negative control. Replace proof of Circular.fixed with its type.",flush=True)
            print("Previous expression", th["value"], "substitute", th["type"],flush=True)
            th["value"]=th["type"]
            proof[i]=json.dumps(obj,separators=(",",":")).encode()+b"\n"
            break
else: raise ValueError('Missing theorem')
r=subprocess.run(["nanoda_bin.exe","negative.json"],input=b"".join(proof),stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
print(r.stdout[:1100].decode("utf-8",errors="replace"))
print("Negative control exit",r.returncode)
if not r.returncode: raise ValueError("Checker accepted the altered proof")

