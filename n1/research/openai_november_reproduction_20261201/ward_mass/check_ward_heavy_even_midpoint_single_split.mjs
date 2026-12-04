const q=(a,b=1n)=>b<0n?[-BigInt(a),-b]:[BigInt(a),b], add=([a,b],[c,d])=>q(a*d+b*c,b*d), neg=([a,b])=>q(-a,b), sub=(a,b)=>add(a,neg(b)), mul=([a,b],[c,d])=>q(a*c,b*d), inv=([a,b])=>q(b,a), sq=a=>mul(a,a);
const m=(a,b,c,d)=>[a,b,c,d].map(x=>typeof x==="object"?x:q(x));
const T=([a,b,c,d])=>[a,c,b,d], plus=(A,B)=>A.map((x,i)=>add(x,B[i])), minus=(A,B)=>A.map((x,i)=>sub(x,B[i])), sc=(x,A)=>A.map(y=>mul(x,y));
const mm=(A,B)=>[0,1,2,3].map(i=>add(mul(A[i&2],B[i&1]),mul(A[(i&2)+1],B[(i&1)+2])));
const det=([a,b,c,d])=>sub(mul(a,d),mul(b,c)), mi=A=>sc(inv(det(A)),[A[3],neg(A[1]),neg(A[2]),A[0]]), tr=A=>add(A[0],A[3]), frob=A=>A.map(sq).reduce(add);
const psd=A=>A[0][0]>=0n&&A[3][0]>=0n&&sub(A[1],A[2])[0]===0n&&det(A)[0]>=0n;
const eq=(A,B)=>A.every((x,i)=>sub(x,B[i])[0]===0n);
const I=m(1,0,0,1);let seed=34389,n=0,noncomm=0;
function rnd(k){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>12)%k;}
for(let i=0;i<2048;i++){
 let C=m(q(1+rnd(15),16n),0,0,q(1+rnd(15),16n)), Cm=minus(I,C);
 let Q=m(10+rnd(5),rnd(7)-3,rnd(7)-3,10+rnd(5));Q[2]=Q[1];
 let M=m(10+rnd(5),rnd(7)-3,rnd(7)-3,10+rnd(5));M[2]=M[1];
 const P=plus(C,sc(q(1,8n),Q)), Pm=plus(Cm,sc(q(1,8n),M)), X=plus(P,Pm), Xi=mi(X);
 const A=plus(mm(P,mm(mi(C),P)),mm(Pm,mm(mi(Cm),Pm)));
 const R=minus(P,mm(X,C)), W=minus(A,mm(X,X));
 const expansion=mm(R,mm(plus(mi(C),mi(Cm)),T(R)));
 if(!eq(W,expansion)||!psd(minus(W,sc(q(4),mm(R,T(R))))))throw Error("Schur regression variance");
 const K=minus(mm(Xi,P),mm(P,Xi));
 if(sub(tr(mm(Xi,mm(W,Xi))),frob(K))[0]<0n)throw Error("skew deficit");
 n+=3;if(frob(K)[0]!==0n)noncomm++;
}
console.log(n+' exact split/regression checks; '+noncomm+' noncommuting fixtures');
