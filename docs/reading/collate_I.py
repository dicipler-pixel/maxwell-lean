"""One-based line addresses and lexical overlap by chapter in the two Archive OCR transcripts.
Run python3 collate_I.py <folder-with-transcripts> > concordance_I.csv.
The required transcripts are ITEMID.txt, with IDs below. No network or dependencies.
"""
from pathlib import Path
import csv, re, sys, hashlib
from collections import Counter
scans=['electricandmagne01maxwrich','treatiseonelectr01maxwrich']
starts=[[1,85,458,1600,3241,5066,6276,6813,8002,8873,9264,9708,10100,11372,12018,14100,15705,17542,17881,18071,18442,18994,19557,20048,20542,21372,22218,23040,24639,25416],[1,95,529,1690,3348,5195,6786,7827,9491,10201,10565,10969,11350,13290,13922,16118,17950,19769,20100,20292,20664,21221,21777,22277,22718,23580,24349,25122,26613,27307]]
labels=['Front','Prefaces','Contents','Preliminary']+['I.'+str(i) for i in range(1,14)]+['II.'+str(i) for i in range(1,13)]+['End matter']
def grams(lines):
 words=re.findall('[a-z]+',re.sub(r'-\s*\n\s*','', '\n'.join(lines)).lower())
 return Counter(tuple(words[i:i+8]) for i in range(len(words)-7))
if __name__=='__main__':
 tabs=[]
 for ed,name in enumerate(scans):
  data=Path(sys.argv[1],name+'.txt').read_bytes()
  print(name,hashlib.sha256(data).hexdigest(),file=sys.stderr)
  tab=['']+data.decode().split('\n')
  starts[ed].append(len(tab));tabs.append(tab)
 out=csv.writer(sys.stdout,lineterminator='\n')
 out.writerow(['section','A_from','A_to','B_from','B_to','A_windows','B_windows','common_8_word_windows','A_retention_pct','B_reuse_pct'])
 for i,label in enumerate(labels):
  a,b,c,d=[n for start in starts for n in (start[i],start[i+1]-1)]
  x,y=grams(tabs[0][a:b+1]),grams(tabs[1][c:d+1])
  n=sum((x&y).values())
  out.writerow([label,a,b,c,d,x.total(),y.total(),n,round(n*100/max(1,x.total()),1),round(n*100/max(1,y.total()),1)])
