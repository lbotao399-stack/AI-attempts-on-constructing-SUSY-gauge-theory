// Exact center-cochain replay for A09. Algebraic fixtures (L=4) do not assert
// lattice admissibility. Bounds for the actual L=20 chart are checked separately.
const L=4,N=L**4,Q=100*L*L,mu=[0,1,2,3], pairs=mu.flatMap(i=>mu.filter(j=>j>i).map(j=>[i,j]));
const triples=mu.flatMap(i=>mu.filter(j=>j>i).flatMap(j=>mu.filter(k=>k>j).map(k=>[i,j,k])));
const x=n=>mu.map(i=>(n/L**i|0)%L), ix=v=>v.reduce((a,b,i)=>a+b*L**i,0);
const mod=(a,b)=>(a%b+b)%b, parity=a=>mod(a,2), sh=(n,i)=>ix(x(n).map((v,k)=>k===i?(v+1)%L:v));
const dl=(l,n,i,j)=>l[n][i]+l[sh(n,i)][j]-l[sh(n,j)][i]-l[n][j];
const d2=(F,n,i,j,k)=>F[sh(n,i)][j][k]-F[n][j][k]-F[sh(n,j)][i][k]+F[n][i][k]+F[sh(n,k)][i][j]-F[n][i][j];
let checks=0;
const check=(a,msg)=>{checks++;if(!a)throw Error(msg||'failed')};
for(let bits=0;bits<64;bits++){
 const flux=pairs.map((_,j)=>(bits>>j&1)===1?(j%2?-1:1):0), F0=mu.map(i=>mu.map(j=>0));
 pairs.forEach(([i,j],k)=>F0[i][j]=100*flux[k]);
 const l=Array.from({length:N},(_,n)=>{const v=x(n), y=mu.map(()=>0);pairs.forEach(([i,j],k)=>{y[j]+=100*flux[k]*v[i];if(v[i]===L-1)y[i]-=100*flux[k]*L*v[j]});return y.map(z=>mod(z,Q));});
 const h=Array.from({length:N},(_,n)=>mu.map(i=>((3*n+7*i+11*bits)%5)-2));
 const F=Array.from({length:N},(_,n)=>mu.map(i=>mu.map(j=>i<j?F0[i][j]+dl(h,n,i,j):0)));
 const lf=l.map((g,n)=>g.map((v,i)=>v+h[n][i]));
 const lam=Array.from({length:N},(_,n)=>mu.map(i=>parity(n+3*i+bits+n*i)));
 const B=Array.from({length:N},(_,n)=>mu.map(i=>mu.map(j=>i<j?parity((dl(lf,n,i,j)-F[n][i][j])/Q):0)));
 const shifted=lf.map((g,n)=>g.map((v,i)=>v+Q*lam[n][i]));
 const ch=lf.map((g,n)=>g.map((v,i)=>v-0.5*h[n][i]));
 for(let n=0;n<N;n++){
  for(const [i,j] of pairs){
   const raw=dl(lf,n,i,j), wp=F[n][i][j], Bw=B[n][i][j];
   check((raw-wp)%Q===0);
   const raw2=dl(shifted,n,i,j), Bw2=parity(Bw+dl(lam,n,i,j));
   check((raw2-Bw2*Q-wp)%(2*Q)===0);
   check((2*dl(ch,n,i,j)-wp-F0[i][j])%(2*Q)===0);
  }
  for(const [i,j,k] of triples){check(d2(F,n,i,j,k)===0);check(parity(d2(B,n,i,j,k))===0);}
 }
 const per=pairs.map(([i,j],ind)=>{const C=mu.filter(k=>k!==i&&k!==j);const sum=cc=>Array.from({length:N},(_,n)=>n).filter(n=>x(n)[C[0]]===cc[0]&&x(n)[C[1]]===cc[1]).reduce((a,n)=>[a[0]+F[n][i][j],a[1]+B[n][i][j]],[0,0]);const p0=sum([0,0]),p1=sum([L-1,L-1]);check(p0[0]===Q*flux[ind]&&p1[0]===p0[0]);check(parity(p0[1])===parity(flux[ind])&&parity(p1[1])===parity(flux[ind]));return parity(p0[1]);});
 const pf=v=>v[0]*v[5]-v[1]*v[4]+v[2]*v[3];
 check(parity(pf(per))===parity(pf(flux)));
 check(mod(2*pf(flux.map((v,k)=>v+2*((5*k+bits)%7-3))),4)===mod(2*pf(flux),4));
}
check(16n*59n**2n<57599n,'arcsin upper bound');
check(59n*(59n-30n)>16n,'strict trisection straight line');
check(22n*120n<7n*400n,'positive weight cap at L=20');
check(22n*240n<7n*800n,'strict positivity of both convolution factors');
console.log({checks,cochainFixtures:64,actualFiniteChart:'20^4; m12=m34=1; trisection gap and actual positive weight ratios certified'});

