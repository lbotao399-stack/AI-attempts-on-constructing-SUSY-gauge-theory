// Exact rational phase-moment and cancellation check, independent of the inherited AP replay.
let checks=0;
for(let b=3n;b<=2187n;b*=3n){
 const d=(b-1n)/2n, den=(b+1n)**2n; let sum=0n;
 for(let x=-d;x<=d;x++){const q=den-16n*x*x;sum+=q;
   if((q===0n)!==(4n*(x<0n?-x:x)===b+1n))throw Error('phase zero');
   if((q>0n)!==(4n*(x<0n?-x:x)<b+1n))throw Error('phase threshold');
   checks+=2;
 }
 if(3n*(b+1n)*sum!==(7n-b)*b*den)throw Error('uniform phase average');
 if((sum<0n)!==(b>=9n))throw Error('native ternary sign');
 checks+=2;
}
console.log('PASS '+checks+' exact phase moment and threshold comparisons');
