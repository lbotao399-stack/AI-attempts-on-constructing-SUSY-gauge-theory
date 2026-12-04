const M=[[[25n,0n],[0n,0n]],[[0n,0n],[0n,25n]],[[9n,12n],[12n,16n]],[[16n,-12n],[-12n,9n]]];
const scale=(A,k)=>A.map(row=>row.map(x=>x*k)),add=(A,B)=>A.map((row,i)=>row.map((x,j)=>x+B[i][j])),sub=(A,B)=>add(A,scale(B,-1n)),mul=(A,B)=>A.map(row=>[0,1].map(j=>row[0]*B[0][j]+row[1]*B[1][j])),tr=A=>A[0][0]+A[1][1],psd=A=>A[0][0]>=0n&&A[1][1]>=0n&&A[0][0]*A[1][1]>=A[0][1]*A[1][0];
let seed=76,n=0,noncommute=0;const rnd=()=>seed=(Math.imul(seed,1664525)+1013904223)>>>0;
for(let i=0;i<4096;i++){
 const l=M.map(()=>BigInt((rnd()>>>10)%17)), s=M.map(()=>rnd()>0x7fffffff?1n:-1n);
 const X=M.map((A,k)=>scale(A,l[k])).reduce(add), B=M.map((A,k)=>scale(A,l[k]*l[k])).reduce(add), D=M.map((A,k)=>scale(A,l[k]*s[k])).reduce(add);
 // X,D denominator 800, B denominator 12800.
 const variance=sub(scale(B,50n),mul(X,X)); const comm=sub(mul(B,D),mul(D,B))[0][1]; const commDen=10240000n, varDen=640000n;
 if(!psd(variance)||!psd(sub(scale(X,16n),B))||!psd(add(X,D))||!psd(sub(X,D)))throw Error('necessary cone');
 n+=4;
 if(comm*comm*varDen>16n*tr(variance)*commDen*commDen)throw Error('commutator bound');
 n++;if(comm!==0n)noncommute++;
}
if(noncommute===0)throw Error('missing noncommuting test');
console.log(n+' exact checks; '+noncommute+' noncommuting fixtures');
