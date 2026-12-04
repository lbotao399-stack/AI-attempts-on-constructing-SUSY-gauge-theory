const sum=a=>a.reduce((x,y)=>x+y,0n);
let checks=0;
for(let run=1;run<=512;run++){
const seed=BigInt(run), M=Array.from({length:4},(_,j)=>[1n,2n,3n,4n].map((v,d)=>Number((seed*37n+v*17n+BigInt(j*d*3+1))%23n)-11)).map(a=>a.map(BigInt));
const a0=[8n+seed%5n,4n,3n,1n],b0=[7n+seed%6n,4n,2n,1n],j=2n;
for(const s0 of [a0,b0]){
 const aj=s0.map(x=>x**j),S=sum(aj),P=aj[0],R=sum(aj.map(x=>x*x));
 if(R>P*S||R<P*P||R>P*P+(S-P)*(S-P)||2n*R<=S*S)throw Error("purity");
 const an=s0.map(x=>x**6n),Sn=sum(an);
 if(Sn>P**3n+(S-P)**3n)throw Error("thermal fraction");
 checks+=5;
}
for(const [k,l] of [[2n,4n],[4n,2n]]){
 const a=a0.map(x=>x**k),b=b0.map(x=>x**l),SA=sum(a),SB=sum(b);
 let B=0n, UA=0n,UB=0n;
 for(let i=0;i<4;i++)for(let d=0;d<4;d++){
 const z=M[i][d]**2n; B+=a[i]*b[d]*z; UA+=a[i]*z; UB+=b[d]*z;
 }
 if(B-a[0]*b[0]*M[0][0]**2n>(SA-a[0])*UB+(SB-b[0])*UA)throw Error("off-top native trace");
 checks++;
}
}
console.log(checks+" exact parity purity, thermal-tail and overlap checks passed");
