"""Check Maxwell's one-declaration-per-line convention before build and audit."""
from pathlib import Path
from collections import Counter
import re,sys

def lean_code(text):
    # Strip strings, comments and nested documentation blocks, retaining line boundaries.
    depth=0
    for line in text.splitlines():
        out=[]
        i=0
        while i<len(line):
            if line.startswith('/-',i):
                depth+=1
                i+=2
            elif depth:
                if line.startswith('-/',i):
                    depth-=1
                    i+=2
                else:
                    i+=1
            elif line.startswith('--',i):
                break
            elif line[i]=='"':
                i+=1
                while i<len(line) and line[i]!='"':
                    i+=2 if line[i]=='\\' else 1
                i+=1
            else:
                out.append(line[i])
                i+=1
        yield ''.join(out)

reported=re.findall(r'^#print axioms Maxwell\.(\S+)',Path('scripts/Axioms.lean').read_text(),re.M)
declared=[]
files=sorted(Path('Maxwell').rglob('*.lean'))
for f in files:
    for line in lean_code(f.read_text()):
        m=re.search(r'\b(?:theorem|lemma)\s+([^\s:({\[]+)',line)
        if m: declared.append(m[1])
needed=Counter(declared)-Counter(reported)
extra=Counter(reported)-Counter(declared)
if needed or extra or len(set(reported))!=len(reported) or len(reported)<313:
    sys.exit(f"Audit mismatch. Missing {needed}, extra {extra}, expected at least 313 unique names")
print(f"{len(reported)} named declarations in audit across {len(files)} modules")
