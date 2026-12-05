// Exact symmetric bridge signed edge + killing decomposition, no physical sampling.
let count=0;
for(let t=1;t<=81;t++)for(let s=1;s<=57;s++){
 const n=3+(t+s)%7,L=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>1+(t+(i+1)*(j+1)*s)%23));
 const a=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>((i+j+1)*t+(i+1)*(j+1)*s)%15-7));
 // Entries of c are a/8. Compare 16 times both exact losses.
 const b=Array.from({length:n},(_,i)=>((i+3)*t*s)%47-21);
 let D=0,edge=0,kill=0;
 for(let i=0;i<n;i++)for(let j=0;j<n;j++){
  D+=2*L[i][j]*(8*b[j]**2-a[i][j]*b[i]*b[j]);
  edge+=L[i][j]*Math.abs(a[i][j])*(b[i]-Math.sign(a[i][j])*b[j])**2;
  kill+=2*L[i][j]*(8-Math.abs(a[i][j]))*b[j]**2;
  if(a[i][j]!==a[j][i]||L[i][j]!==L[j][i])throw Error('not symmetric');
  count+=2;
 }
 if(D!==edge+kill)throw Error('wrong loss');
 if(D<0||kill<0||edge<0||D<kill)throw Error('not positive');
 count+=5;
}
console.log('passed '+count+' exact signed boundary energy assertions');

// passed 392473 exact signed boundary energy assertions
