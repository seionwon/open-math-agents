"""Package the exact lower polynomials and the small finite checks."""
import bz2,csv,io,json,sys
from pathlib import Path
folder=Path(sys.argv[1]);start,end=map(int,sys.argv[2:4]);stem=Path(sys.argv[4])
records=[json.loads((folder/f'degree-{i}.json').read_text()) for i in range(start,end+1)]
data=json.dumps(records,separators=(',',':')).encode()+b'\n'
stem.with_suffix('.json.bz2').write_bytes(bz2.compress(data,compresslevel=9))
with stem.with_suffix('.csv').open('w',newline='') as f:
    writer=csv.writer(f,lineterminator='\n')
    writer.writerow(['degree','nonnegative_tail_from_n','direct_check_through_n','minimum_direct','first_strictly_positive_n','number_of_pair_periods','total_residue_polynomials'])
    for r in records:
        writer.writerow([r['degree'],r['tail_from'],r['direct_through'],r['minimum_direct'],r['first_positive'],len(r['periods']),sum(r['periods'])])
print('degrees',start,end,'bytes',len(data),'maximum tail origin',max(r['tail_from'] for r in records))
