"""Compare all chapter bodies, read two IA OCR files, Python 3. No network.
Usage: python collate_II.py path/to/corpus > concordance_II.csv
Counts distinct three-word sequences in each chapter and their overlap.
Excludes single letters and numbers. No inference about equation agreement.
"""
import csv, sys
import re
from pathlib import Path
aa=[1701,2779,3278,4022,4664,5713,6468,8227,8636,9547,10481,11398,11575,12154,12749,13024,13953,14649,15098,15913,17507,18241,19027,20121,21060,21374,21937,22753,23724,24779,25196,25909]
bb=[1585,2627,3163,3905,4540,5656,6496,8216,8622,9583,10552,11467,11644,12210,12797,13069,14017,14764,15183,16094,17678,18443,20575,21657,22593,22958,23511,24333,25362,26411,26834,27538]
a,b=[(Path(sys.argv[1]) / (f+'maxwrich.txt')).read_text().split('\n') for f in ['electricandmagne02','treatiseonelect02']]
def words(x):return re.findall('[a-z]{2,}',x.lower())
def read(x,l,k):
 flat=' '.join(x[l-1:k-1])
 seq=words(flat)
 return set(zip(seq,seq[1:],seq[2:])),len(seq)
if __name__=='__main__':
 out=csv.writer(sys.stdout, lineterminator='\n')
 out.writerow(['part','chapter','start1873','start1881','word_count1873','word_count1881','trigrams1873','trigrams1881','shared_trigrams'])
 for i,(u,v) in enumerate(zip(aa[:-1],bb[:-1])):
  X,n=read(a,u,aa[i+1])
  Y,m=read(b,v,bb[i+1])
  out.writerow([3 if i<8 else 4,i+1 if i<8 else i-7,u,v,n,m,len(X),len(Y),len(X&Y)])
