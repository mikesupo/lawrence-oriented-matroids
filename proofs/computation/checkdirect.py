from pathlib import Path
import csv
d=list(csv.DictReader(Path('direct.csv').read_text().splitlines()))
orig={(int(x['r']),int(x['n'])):(int(x['maximum']),int(x['second'])) for x in csv.DictReader(Path('expected_raw.csv').read_text().splitlines())}
assert len(d)==5
for i,row in enumerate(d,13):
    r,n,b,count,c,s,y=row.values()
    assert int(r)==i and int(n)==i+3 and int(count)==(int(b)<<int(n)) and y=='PASS'
    assert orig[int(r),int(n)]==(int(c),int(s))
print('boards',sum(int(v['selected_boards']) for v in d),'pairs',sum(int(v['board_word_pairs']) for v in d))
