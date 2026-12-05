// Exact modular replay, p prime. Covers compact one-link geometry and block resolvent.
const p=1000003;
const mod = x => (x%p+p)%p;
function pow(a,n){let r=1; while(n){if(n%2)r=mod(r*a);a=mod(a*a);n=Math.floor(n/2)}return r}
const inv=a=>{if(!mod(a))throw Error('singular');return pow(mod(a),p-2)};
const zz=(n,m=n)=>Array.from({length:n},()=>Array(m).fill(0));
const Id=n=>zz(n).map((r,i)=>r.map((_,j)=>+(i===j)));
const plus=(A,B)=>A.map((r,i)=>r.map((x,j)=>mod(x+B[i][j])));
const sc=(A,c)=>A.map(r=>r.map(x=>mod(x*c)));
const mm=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((s,x,k)=>mod(s+x*B[k][j]),0)));
function MI(A){const n=A.length;const M=A.map((r,i)=>[...r,...Id(n)[i]]);for(let i=0;i<n;i++){let k=i;while(k<n&&!M[k][i])k++;if(k===n)throw Error('singular matrix');[M[i],M[k]]=[M[k],M[i]];const f=inv(M[i][i]); M[i]=M[i].map(x=>mod(x*f));for(let l=0;l<n;l++)if(l!==i){const f=M[l][i];M[l]=M[l].map((x,j)=>mod(x-f*M[i][j]));}}return M.map(r=>r.slice(n))}
const tr=A=>A[0].map((_,i)=>A.map(r=>r[i]));
const blocks=(A,B,C,D)=>[...A.map((r,i)=>[...r,...B[i]]),...C.map((r,i)=>[...r,...D[i]])];
let ct=0;
const eq=(a,b)=>{if(mod(a)!==mod(b))throw Error('mismatch');ct++};
const em=(A,B)=>A.forEach((r,i)=>r.forEach((x,j)=>eq(x,B[i][j])));
const rot=(a,b,c,d)=>{let f=inv(a*a+b*b+c*c+d*d);return sc([[a*a+b*b-c*c-d*d,2*(b*c-a*d),2*(b*d+a*c)],[2*(b*c+a*d),a*a-b*b+c*c-d*d,2*(c*d-a*b)],[2*(b*d-a*c),2*(c*d+a*b),a*a-b*b-c*c+d*d]],f)};
for(let n=1;n<=31;n++) for(let k=1;k<=41;k++){
 const R=rot(1,n,k,n-k), I=Id(3), Z=zz(3), d=mod(n*inv(124)), g=mod(d+inv(4)), e=mod((k-n)*inv(57));
 em(mm(R,tr(R)),I);
 const r=plus(R,sc(I,-1)), rt=tr(r), V=blocks(Z,Z,sc(rt,-1),Z), G=blocks(sc(I,g),sc(I,d),sc(I,e),sc(I,g));
 const A=plus(Id(6),mm(G,V)), T=plus(I,sc(rt,-d));
 em(A,blocks(T,Z,sc(rt,-g),I));
 const V2=blocks(Z,sc(r,-1),Z,Z), G2=blocks(sc(I,g),sc(I,e),sc(I,d),sc(I,g));
 em(plus(Id(6),mm(G2,V2)),blocks(I,sc(r,-g),Z,plus(I,sc(r,-d))));
 const D=G, W=blocks(Z,sc(I,k),sc(I,n),Z), X=plus(D,W);
 try {
 const L=MI(plus(Id(6),mm(X,V))), B=MI(plus(Id(6),mm(D,V))), C=MI(plus(Id(6),mm(V,D)));
 em(plus(mm(L,X),sc(mm(B,D),-1)),mm(mm(L,W),C));
 } catch(err){if(err.message!=='singular matrix')throw err}
 let x=mod((n+k)*inv(k));let t=mod(inv(1+2*x));let h=mod(2*x*t);
 eq(2*t*t-(1-2*t-h*h),3*t*t);
}
console.log('passed '+ct+' exact assertions');

// passed 149978 exact assertions
