// Actual AP matrix and Dirichlet odd-sector exact comparison, m=1..4.
const p=1009,M=x=>((x%p)+p)%p;
const pow=(x,n)=>{let y=1;while(n){if(n%2)y=M(y*x);x=M(x*x);n=Math.floor(n/2)}return y};
const inv=x=>pow(M(x),p-2);
const Z=n=>Array.from({length:n},()=>Array(n).fill(0));
function inverse(A){const n=A.length,B=A.map((r,i)=>[...r,...Array.from({length:n},(_,j)=>+(i===j))]);
 for(let i=0;i<n;i++){let k=i;while(k<n&&!B[k][i])k++;if(k===n)return null;[B[k],B[i]]=[B[i],B[k]];
 const z=inv(B[i][i]);B[i]=B[i].map(x=>M(z*x));for(let j=0;j<n;j++)if(j!==i){const t=B[j][i];B[j]=B[j].map((x,k)=>M(x-t*B[i][k]));}}
 return B.map(r=>r.slice(n));
}
const act=(A,v,t)=>A.map(row=>M(t*M(row.reduce((s,x,i)=>s+x*v[i],0))));

// r_m scalar, g_m gamma: true antiperiodic recurrence including its midpoint.
let cnt=0,skip=0;const ok=b=>{if(!b)throw Error("exact reflected arc");cnt++};
for(const N of [30,32,42,66,72,78,96])for(const q of [2,3,5,11]){
 const qi=inv(q),d=M(q+qi),h=M(d-2),AP=Z(N);
 for(let i=0;i<N;i++){AP[i][i]=d;AP[i][(i+1)%N]=i===N-1?1:-1;AP[i][(i+N-1)%N]=i===0?1:-1;}
 const A=inverse(AP.map(r=>r.map(M)));if(!A){skip++;continue}
 let ga=Array(N).fill(1),ra=Array(N).fill(0);ga[0]=0;ra[0]=1;
 for(let m=1;m<=4;m++){
  ga=act(A,ga,h);ra=act(A,ra,h);ok(ga[0]===0);ok(ra[N/2]===0);
  let x=ra[0];
  for(let t=1;t<N;t++){
   ok(M(ra[t]+ra[N-t])===0);ok(ga[t]===ga[N-t]);
   ok(M(ga[t]-ga[t-1])===M(ra[t]+ra[t-1]));
   ok(ga[t]===M(x+ra[t]));x=M(x+2*ra[t]);
  }
 }
}
console.log(cnt+" exact scalar/gamma reflected recurrence checks; "+skip+" singular field skips");